-- Prove2me | Theorems.hex_a2.hex_3d.Thm_Formalism_MainNotions_G_GLWeightTheory_isotypic_component_weight_mem
-- name    : Formalism.MainNotions.G.GLWeightTheory.isotypic_component_weight_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:33:00.616196+00:00
-- url     : https://prove2.me/theorems/a23d1d06-44b8-500f-a493-d6454324c418
-- title:
--   GLWeight Theory: isotypic component weight mem
-- statement:
--   The GLWeight Theory construction uses the isotypic component weight mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L194-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/IsotypicProjectionCommutesOperators.lean#L194-L214

import Definitions.hex_63.hex_0b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_StableSubspaceCompleteReducibility
import Definitions.hex_68.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectionCommutesOperators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {R : Type} [Field R] [CharZero R] {ι : Type} [Fintype ι] (LL : Letters ι) {n : ℕ} (S : Set ι)

theorem Formalism.MainNotions.G.GLWeightTheory.isotypic_component_weight_mem (hCR : StableSubspaceCompleteReducibility) (hRel : PolynomialOperatorsGLRelations) (hWt : MonomialsAreWeightVectors) (hFin : PolynomialLocallyFinite) (hDP : DividedPowerFormulaCharZero) (hBin : BinomialFormulaCharZero)
    (e : (Fin n → ℤ) → Module.End R (MvPolynomial (ι × Fin n) R))
    (he : ∀ mu, IsIsoProj (glOps R n LL S) mu (e mu)) (G : MvPolynomial (ι × Fin n) R) (mu : Fin n → ℤ)
    (hne : e mu G ≠ 0) : mu ∈ polWts LL S (polGenSub R LL S G) := by sorry
