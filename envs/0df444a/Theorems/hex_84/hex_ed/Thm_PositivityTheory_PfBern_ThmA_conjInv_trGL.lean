-- Prove2me | Theorems.hex_84.hex_ed.Thm_PositivityTheory_PfBern_ThmA_conjInv_trGL
-- name    : PositivityTheory.PfBern.ThmA.conjInv_trGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:40:14.64075+00:00
-- url     : https://prove2.me/theorems/84ed205c-b0c2-5bdc-9f3a-b5782398a04f
-- title:
--   Thm A: conj Inv tr GL
-- statement:
--   The Thm A construction uses the conj Inv tr GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/TheoremAFromLeviTranspose/TheoremAOfLeviTranspose.lean#L201-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/BernsteinUnitaryProducts/BernsteinTheoremA/TheoremAFromLeviTranspose/TheoremAOfLeviTranspose.lean#L201-L215

import Mathlib
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
import Definitions.hex_d2.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TransposeInvariantOfConjInvariantDistributionGL
import Definitions.hex_0c.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_TheoremAFromLeviTranspose_TheoremAOfLeviTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.BZMir GlobalTheory.GelfandKazhdan
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.ThmA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.PfBern.ThmA.conjInv_trGL {n : ℕ} (T : SB (GL (Fin (n + 1)) k) →ₗ[ℂ] ℂ) (hT : TrInv T) (g : GL (Fin (n + 1)) k)
    (hg : ConjInv T g⁻¹) : ConjInv T (trGL g) := by sorry
