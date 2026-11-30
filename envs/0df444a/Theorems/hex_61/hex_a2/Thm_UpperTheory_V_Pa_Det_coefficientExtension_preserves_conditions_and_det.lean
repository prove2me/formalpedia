-- Prove2me | Theorems.hex_61.hex_a2.Thm_UpperTheory_V_Pa_Det_coefficientExtension_preserves_conditions_and_det
-- name    : UpperTheory.V.Pa.Det.coefficientExtension_preserves_conditions_and_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T13:13:16.899431+00:00
-- url     : https://prove2.me/theorems/61a2c74f-0a2c-57c6-8e02-39e368830dce
-- title:
--   Det: coefficient Extension preserves conditions and det
-- statement:
--   The Det construction uses the coefficient Extension preserves conditions and det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/CoefficientExtensionPreservesConditionsAndDet.lean#L49-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/DeterminantPadicFree/CoefficientExtensionPreservesConditionsAndDet.lean#L49-L108

import Definitions.hex_76.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_FrameWith
import Definitions.hex_69.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_ExtFree
import Definitions.hex_84.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DeterminantPadicFree_CoefficientExtensionPreservesConditionsAndDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.Det.coefficientExtension_preserves_conditions_and_det :
    ∀ {l : ℕ} [Fact l.Prime] {F : GFrame l} {n : ℕ} (x x' : NP F n) (j : x.A →+* x'.A), x.Ext x' j → (∀ D : Subgroup F.G₀, x.N4 D → x'.N4 D) ∧ (x.N3 → x'.N3) ∧ GDet.ofRep (mat x'.ρ) = (GDet.ofRep (mat x.ρ)).map j := by sorry
