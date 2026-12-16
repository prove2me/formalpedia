-- Prove2me | Theorems.hex_a9.hex_e4.Thm_AdaptiveRefresh_Main_Reduction_scheduler_sampler_lifetime_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_sampler_lifetime_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T13:03:41.981369+00:00
-- url     : https://prove2.me/theorems/a9e4b53d-664b-5b9a-a7ba-2ee4014fed8e
-- title:
--   A live sampler retains its checkpoint and charges work from its original birth
-- statement:
--   A saved sampler resumes the same run. Its output ordinal and deletion budget follow the original birth certificate, and a callback extends the work account by the charged amount.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_db.hex_0a.Def_AdaptiveRefresh_Main_Reduction_SchedulerSamplerLifetime

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1150000
open VehicleRoutingSurvey.Routing
open AdaptiveRefresh.Main.RAMImplementation

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_sampler_lifetime_specifications :
  (∀ {strength : ℕ} {η : ℝ} {b : PieceBatch}
    {S : Strategy} {ω : BucketTape} {paused : InteractionState}
    (saved : SchedulerSamplerCheckpoint strength η b S ω paused)
    (msg : EncodedUpdate) (reply : S paused.history = msg),
    resumeYield b.start.parent.length b.start.live.length 0 b.start.live.length true paused msg =
      supplyRealParameter 2000 (10000*strength : ℕ)
        (supplyRealParameter 2001 0 (interaction (sampledRefreshProgram strength) b.start.parent.length b.start.live.length 0
          b.start.live.length η b.start.live true S ω (saved.tick+1)))) ∧
  (∀ {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η batch paused),
    let P := sampledRefreshProgram strength
    let n := batch.start.parent.length
    let m := batch.start.live.length
    ∃ snapshot, snapshot.work = paused.work ∧
      (interaction P n m 0 m η batch.start.live true actual.strategy actual.tape (actual.saved.tick+1)).outputs[
        paused.outputs.length-1]? = some snapshot) ∧
  (∀ {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η batch paused)
    {birthTick : ℕ} {birth : Snapshot}
    (birthSeen : (interaction (sampledRefreshProgram strength) batch.start.parent.length batch.start.live.length
      0 batch.start.live.length η batch.start.live true actual.strategy actual.tape birthTick).outputs[0]? = some birth),
    (birth.work : ℝ) ≤ initBudget B batch.start.parent.length batch.start.live.length η ∧
      (paused.work : ℝ)-birth.work ≤ updateBudget B batch.start.live.length (paused.outputs.length-1) η) ∧
  (∀ {strength maxBirth id : ℕ} {B : ResourceBounds} {η : ℝ}
    {b : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η b paused)
    (present : ∃ e ∈ b.checkpoint.live, e.id = id),
    ({b with erasedRev := id::b.erasedRev} : PieceBatch).checkpoint.live.length+1 = b.checkpoint.live.length) ∧
  (∀ {strength maxBirth id : ℕ} {B : ResourceBounds} {η : ℝ}
    {b : PieceBatch} {paused : InteractionState}
    (actual : BernsteinLiveSampler strength maxBirth B η b paused)
    (present : ∃ e ∈ b.checkpoint.live, e.id = id),
    paused.outputs.length ≤ b.start.live.length) ∧
  (∀ {strength maxBirth : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState} {callbackRate : ℕ}
    (actual : BernsteinLiveSampler strength maxBirth B η batch paused)
    (first : paused.outputs.length = 1),
    Nonempty (BernsteinSamplerWork actual callbackRate)) ∧
  (∀ {strength maxBirth callbackRate : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused : InteractionState}
    {actual : BernsteinLiveSampler strength maxBirth B η batch paused}
    (work : BernsteinSamplerWork actual callbackRate),
    (work.birth.work : ℝ) ≤ initBudget B batch.start.parent.length batch.start.live.length η ∧
      (work.updates.virtual : ℝ) ≤ updateBudget B batch.start.live.length work.updates.deletions η) ∧
  (∀ {strength maxBirth callbackRate virtualRate loadRate id : ℕ} {B : ResourceBounds} {η : ℝ}
    {batch : PieceBatch} {paused next : InteractionState}
    {actual : BernsteinLiveSampler strength maxBirth B η batch paused}
    {later : BernsteinLiveSampler strength maxBirth B η {batch with erasedRev := id::batch.erasedRev} next}
    (prior : BernsteinSamplerWork actual callbackRate)
    (sameStrategy : later.strategy = actual.strategy) (sameTape : later.tape = actual.tape)
    (virtualTicks physicalTicks records startup : ℕ)
    (elapsed : next.work = paused.work+(virtualTicks+1)) (published : next.outputs.length = paused.outputs.length+1)
    (growth : next.machine.nm 0 ≤ paused.machine.nm 0+virtualTicks)
    (shrink : paused.machine.nm 0 ≤ next.machine.nm 0+2*(virtualTicks+1))
    (callback : physicalTicks ≤ callbackRate*(virtualTicks+
      (max (paused.machine.nm 0) (next.machine.nm 0)-min (paused.machine.nm 0) (next.machine.nm 0))+1))
    (startupBound : startup ≤ loadRate*records)
    (rate : ∀ j, updateBudget B batch.start.live.length j η ≤ (virtualRate : ℝ)*(j+1)),
    ∃ charge : BernsteinSamplerWork later callbackRate,
      charge.updates.deletions = prior.updates.deletions+1 ∧
      charge.updates.physical = prior.updates.physical+physicalTicks ∧
      let account := charge.updates.toWorkAccount records startup
      account.startupWork ≤ loadRate*account.creationRecords ∧ (account.deletions = 0 → account.deletionWork = 0) ∧
        account.deletionWork ≤ (callbackRate*(3*virtualRate+1))*(account.deletions+1)) ∧
  (∀ {strength maxBirth : ℕ} {η : ℝ} {b : PieceBatch}
    {S : Strategy} {ω : BucketTape} {paused : InteractionState} {B : ResourceBounds}
    (saved : SchedulerSamplerCheckpoint strength η b S ω paused)
    (born : b.start.live = b.checkpoint.birth) (labels : b.start.parent = b.checkpoint.parent)
    (current : paused.G = b.checkpoint.live) (capacity : b.start.live.length ≤ maxBirth)
    (success : Successful (sampledRefreshProgram strength) B b.start.parent.length b.start.live.length 0
      b.start.live.length η b.start.live true S
      (fun live H => opNorm (laplacian b.start.parent.length H-laplacian b.start.parent.length live) ≤
        η*initialMaxDegree b.start.parent.length b.start.live) ω),
    Nonempty (ChildCheckpoint (sampledRefreshProgram strength) B maxBirth η b.checkpoint (readOutput paused.machine))) := by sorry

end AdaptiveRefresh.Main.Reduction
