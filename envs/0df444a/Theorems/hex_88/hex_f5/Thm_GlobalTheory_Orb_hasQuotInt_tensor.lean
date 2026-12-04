-- Prove2me | Theorems.hex_88.hex_f5.Thm_GlobalTheory_Orb_hasQuotInt_tensor
-- name    : GlobalTheory.Orb.hasQuotInt_tensor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:46:06.108264+00:00
-- url     : https://prove2.me/theorems/88f5e75a-a5ab-59e8-bcb5-17c81154a7af
-- title:
--   Orb: has Quot Int tensor
-- statement:
--   The Orb construction uses the has Quot Int tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasOrbIntTensorOfHasOrbInt.lean#L160-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HasOrbIntTensorOfHasOrbInt.lean#L160-L231

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.RestrMeas
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {X W V : Type} {Ya : W → Type} {Yf : V → Type} [Fintype W] [Countable V]
  [Group X] [MeasurableSpace X] [TopologicalSpace X] [IsTopologicalGroup X]
  [SecondCountableTopology X] [BorelSpace X] [LocallyCompactSpace X] [T2Space X]
  [∀ w, Group (Ya w)] [∀ w, MeasurableSpace (Ya w)] [∀ w, TopologicalSpace (Ya w)] [∀ w, IsTopologicalGroup (Ya w)]
  [∀ w, SecondCountableTopology (Ya w)] [∀ w, BorelSpace (Ya w)] [∀ w, LocallyCompactSpace (Ya w)]
  [∀ w, T2Space (Ya w)]
  [∀ v, Group (Yf v)] [∀ v, MeasurableSpace (Yf v)] [∀ v, TopologicalSpace (Yf v)] [∀ v, IsTopologicalGroup (Yf v)]
  [∀ v, SecondCountableTopology (Yf v)] [∀ v, BorelSpace (Yf v)] [∀ v, LocallyCompactSpace (Yf v)]
  [∀ v, T2Space (Yf v)]
  {pa : ∀ w, X →* Ya w} {pf : ∀ v, X →* Yf v} {K : ∀ v, Subgroup (Yf v)} {μa : ∀ w, Measure (Ya w)}
  {μf : ∀ v, Measure (Yf v)} {μ : Measure X} {T : Subgroup X} {Ta : ∀ w, Subgroup (Ya w)} {Tf : ∀ v, Subgroup (Yf v)}
  {qa : ∀ w, T →* Ta w} {qf : ∀ v, T →* Tf v} {dta : ∀ w, Measure (Ta w)} {dtf : ∀ v, Measure (Tf v)} {dt : Measure T}

theorem GlobalTheory.Orb.hasQuotInt_tensor (hX : IsRestrGroup pa pf K) (hμ : IsHaarProd pa pf K μa μf μ) (hT : IsClosed (T : Set X))
    (hTa : ∀ w, IsClosed (Ta w : Set (Ya w))) (hTf : ∀ v, IsClosed (Tf v : Set (Yf v)))
    (ea : ∀ w (t : T), (qa w t : Ya w) = pa w t) (ef : ∀ v (t : T), (qf v t : Yf v) = pf v t)
    (hR : IsRestrGroup qa qf fun v => (K v).subgroupOf (Tf v))
    (hdt : IsHaarProd qa qf (fun v => (K v).subgroupOf (Tf v)) dta dtf dt)
    [∀ w, (dta w).IsMulRightInvariant] [∀ v, (dtf v).IsMulRightInvariant]
    {φa : ∀ w, Ya w → ℂ} {φf : ∀ v, Yf v → ℂ} {ca : W → ℂ} {cf : V → ℂ}
    (ia : ∀ w, LeftInv (Ta w) (φa w)) (jf : ∀ v, LeftInv (Tf v) (φf v))
    (ha : ∀ w, HasQuotInt (Ta w) (dta w) (μa w) (φa w) (ca w))
    (hf : ∀ v, HasQuotInt (Tf v) (dtf v) (μf v) (φf v) (cf v))
    (h1 : ∀ᶠ v in cofinite, φf v = ((Tf v : Set (Yf v)) * (K v : Set (Yf v))).indicator 1) :
    (∀ᶠ v in cofinite, cf v = 1) ∧
      HasQuotInt T dt μ (fun x => (∏ w, φa w (pa w x)) * ∏ᶠ v, φf v (pf v x)) ((∏ w, ca w) * ∏ᶠ v, cf v) := by sorry
