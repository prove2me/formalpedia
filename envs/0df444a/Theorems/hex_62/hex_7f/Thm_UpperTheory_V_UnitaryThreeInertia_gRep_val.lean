-- Prove2me | Theorems.hex_62.hex_7f.Thm_UpperTheory_V_UnitaryThreeInertia_gRep_val
-- name    : UpperTheory.V.UnitaryThreeInertia.gRep_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:30:06.09271+00:00
-- url     : https://prove2.me/theorems/627f3282-781d-4117-b659-640c1ecb4203
-- title:
--   Unitary Three Inertia: g Rep val
-- statement:
--   The Unitary Three Inertia construction uses the g Rep val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AdjointDiagonalRepPreservesWeightPiece.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AdjointDiagonalRepPreservesWeightPiece.lean#L89-L90

import Definitions.hex_dd.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_BaseRepGL3NormalisedOfPsiEqOne
import Definitions.hex_b5.hex_47.Def_ReciprocityTheory_GaloisValuations_ContinuousConstSMulQuotient
import Definitions.hex_05.hex_95.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AdjointDiagonalRepPreservesWeightPiece
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix IsLocalRing ReciprocityTheory.Gal UpperTheory.V.U3
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia
variable {k : Type} [CommRing k] {D : Type} [Group D]

theorem UpperTheory.V.UnitaryThreeInertia.gRep_val (η : D →* ℤˣ) (Ψ : D →* kˣ) (j : ℤ) (g : D) (X : Gb k j) :
    (gRep η Ψ j g X).val = adRep (r0 η Ψ) g X.val := by sorry
