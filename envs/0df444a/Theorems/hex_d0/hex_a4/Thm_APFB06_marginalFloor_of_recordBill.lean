-- Prove2me | Theorems.hex_d0.hex_a4.Thm_APFB06_marginalFloor_of_recordBill
-- name    : APFB06.marginalFloor_of_recordBill
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-12-01T01:37:23.534961+00:00
-- url     : https://prove2.me/theorems/d0a44d50-af23-5a8a-94f1-d4934407f6f8
-- title:
--   The B06 process bill gives the B05 marginal floor
-- statement:
--   For the entire original domain of tested distinction tasks in a context, let a feasible family and its extension by one task both be within capacity. If that task needs support absent from every sufficiently near-optimal protocol serving the smaller family, then adding it increases the infimal family cost by at least the context’s positive per-record price.
--
--   $$\kappa_\Gamma(S\cup\{d\})-\kappa_\Gamma(S)\ \geq\ \epsilon_\Gamma.$$
--
--   Here family costs are infima over the original serving protocols. The maintained records, whole-word resource, calibration and price are shared with B06. This gives the retained B05 marginal-floor predicate on these original data.
-- source:
--   APF Reconstruction Spine/FOUNDATION_INPUTS.json, B06, revision 2026-11-28.1 (sha256 4ef699503e98598357e5f143f7d0022e40121941678b9cd24052d47010709f80). Author-certified sentences 1–10, 2026-11-27; this interface uses the original occupancy clauses and sentence 7. Process-bill source sha256 7c1097d3c659c5e58c32ac781ace2503e8854fb2529e58e8da9cd1970ae298c2. Narrowed source sha256 4d9fe2a7a9e290ea892962661dadc4516396c7a811600b7b3deee0b8490a7b13. Retained B05 predicate and shared FamilyCost; least-record-count proof from APFPaper1.Source.marginalFloor_of_bill.

import Definitions.hex_85.hex_8b.Def_APFB06_RecordBill
import Definitions.hex_ba.hex_bb.Def_APF_B05_DeclaredInput_r2
import Definitions.hex_67.hex_b0.Def_APF_B06_DeclaredInput
import Mathlib.Tactic.Linarith

/-! B05 on the original tested domain, as a consequence of B06's process bill.
The least-record-count argument is from APFPaper1.Source.marginalFloor_of_bill.
The same protocol, whole-word resource, calibration and maintained support
are used by both the bill and the published family cost. -/
set_option autoImplicit false
open APFPaper1.Continuation APFPaper1.Source
open APFB06

theorem APFB06.marginalFloor_of_recordBill
    {Context : Type*} {Frag : Context → Context → Type*} {Raw R Record : Context → Type*}
    [∀ g, DecidableEq (Record g)]
    (step : (g h : Context) → Frag g h → Raw g → Raw h → Prop)
    (resource : (g : Context) → WordFrom Frag g → R g)
    (calibration : (g : Context) → R g → NNReal) (C : Context → NNReal)
    (D : (g : Context) → Set (APFB01.PhysicalState (Cont step resource calibration C g) → Bool))
    [∀ g, DecidableEq (Task (Cont step resource calibration C g) (D g))]
    (protocols : (g : Context) → Set (WordFrom Frag g))
    (J : (g : Context) → Finset (Task (Cont step resource calibration C g) (D g)) →
      Set {p // p ∈ protocols g})
    (actualJoint : Set (Sigma fun g => OriginalAlignment (Cont step resource calibration C g) (D g)))
    (keptFrag : (g h k : Context) → Frag h k → Finset (Record g))
    (sufficient : (g : Context) → {p // p ∈ protocols g} → Set (Record g) →
      Task (Cont step resource calibration C g) (D g) → Prop)
    (usesToRealize : (g : Context) → {p // p ∈ protocols g} →
      Task (Cont step resource calibration C g) (D g) → Set (Record g) → Prop)
    (epsilon : Context → ℝ)
    (hB06 : OccupancyAndRecordBill step resource calibration C D protocols J actualJoint keptFrag epsilon) :
    APFB05.MarginalFloor (fun g (p : {p // p ∈ protocols g}) => resource g p.val)
      calibration
      (fun g (p : {p // p ∈ protocols g}) => (↑(keptByFragments keptFrag g p.val.2) : Set (Record g)))
      sufficient usesToRealize (fun _ _ => True) (fun g => (C g : ℝ)) epsilon := by sorry
