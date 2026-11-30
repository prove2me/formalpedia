-- Prove2me | Theorems.hex_cf.hex_19.Thm_PositivityTheory_PfBern_Frob_triv_symm_apply
-- name    : PositivityTheory.PfBern.Frob.triv_symm_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T22:23:57.82539+00:00
-- url     : https://prove2.me/theorems/cf19151d-4463-4a61-b1eb-efd02550aa64
-- title:
--   Frob: triv symm apply
-- statement:
--   The Frob construction uses the triv symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/FrobeniusReciprocity/TrivSymmApply.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/FrobeniusReciprocity/TrivSymmApply.lean#L84-L85

import Mathlib
import Definitions.hex_5c.hex_a5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_FrobeniusReciprocity_TensInduction
import Definitions.hex_1c.hex_72.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_FrobeniusReciprocity_TrivSymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set MeasureTheory MeasureTheory.Measure GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Frob
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {H : Subgroup G}
  {X : Type} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  {p : X → G ⧸ H}
variable (hp : ∀ (g : G) (x : X), p (g • x) = g • p x) (σ : Sec H)
variable (hpc : Continuous p)

theorem PositivityTheory.PfBern.Frob.triv_symm_apply (r : G × Fib p) :
    (triv hp σ hpc).symm r = (r.1 • r.2.1, ⟨(σ.s (r.1 : G ⧸ H))⁻¹ * r.1, σ.inv_mul_mem r.1⟩) := by sorry

attribute [defeq] PositivityTheory.PfBern.Frob.triv_symm_apply
