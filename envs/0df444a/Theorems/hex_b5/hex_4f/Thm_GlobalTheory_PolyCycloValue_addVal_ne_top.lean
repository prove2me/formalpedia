-- Prove2me | Theorems.hex_b5.hex_4f.Thm_GlobalTheory_PolyCycloValue_addVal_ne_top
-- name    : GlobalTheory.PolyCycloValue.addVal_ne_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:56:27.656433+00:00
-- url     : https://prove2.me/theorems/b54f4d46-1a95-48b0-a875-f8fd4867d127
-- title:
--   Poly Cyclo Value: add Val ne top
-- statement:
--   The Poly Cyclo Value construction uses the add Val ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationPolynomialAtRootOfUnitySubOne.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ValuationPolynomialAtRootOfUnitySubOne.lean#L87-L88

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_fd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationPrimitiveRootPrimePowSubOneStatement
import Definitions.hex_5f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationAlgebraMapEqStatement
import Definitions.hex_c1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ValuationPolynomialAtRootOfUnitySubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDiscreteValuationRing
open GlobalTheory GlobalTheory.PolyCycloValue
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem GlobalTheory.PolyCycloValue.addVal_ne_top {x : R} (hx : x ≠ 0) : addVal R x ≠ ⊤ := by sorry
