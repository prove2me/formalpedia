-- Prove2me | Theorems.hex_a9.hex_6c.Thm_GlobalTheory_CuspRep_finId_det_locGL
-- name    : GlobalTheory.CuspRep.finId_det_locGL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T10:22:14.99705+00:00
-- url     : https://prove2.me/theorems/a96c1a93-16ec-49d8-ab13-a9eebb90151b
-- title:
--   Cusp Rep: fin Id det loc GL
-- statement:
--   The Cusp Rep construction uses the fin Id det loc GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DifferentiableAtChart.lean#L121-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/DifferentiableAtChart.lean#L121-L131

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsOpenKerFinIdele
import Definitions.hex_5e.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DifferentiableAtChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open scoped ContDiff
open GlobalTheory GlobalTheory.CuspRep
variable (E : Type) [Field E] [NumberField E]
variable {E}

theorem GlobalTheory.CuspRep.finId_det_locGL {a : ℕ} (w : HeightOneSpectrum (𝓞 E)) (g : GL (Fin a) (w.adicCompletion E)) :
    finId E (GeneralLinearGroup.det (locGL E a w g)) = localIdele E w (GeneralLinearGroup.det g) := by sorry
