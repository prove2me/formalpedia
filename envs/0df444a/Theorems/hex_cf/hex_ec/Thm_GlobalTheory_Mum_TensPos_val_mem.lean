-- Prove2me | Theorems.hex_cf.hex_ec.Thm_GlobalTheory_Mum_TensPos_val_mem
-- name    : GlobalTheory.Mum.TensPos.val_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:53:43.148613+00:00
-- url     : https://prove2.me/theorems/cfecef7f-6a89-5c00-aca0-a9f2ab87b508
-- title:
--   Tens Pos: val mem
-- statement:
--   The Tens Pos construction uses the val mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataPsiMemMaximalIdealTendstoZero.lean#L176-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorDataPsiMemMaximalIdealTendstoZero.lean#L176-L184

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_10.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEvenCubicalValuesNotMemMaximalIdealPowStatement
import Definitions.hex_01.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvenCubicalTensorPosDefFormPositiveStatement
import Definitions.hex_27.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitValEqMul
import Definitions.hex_57.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiInIffScalarMem
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiScalarsRelationsUpToBaseUnits
import Definitions.hex_b7.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataPsiMemMaximalIdealTendstoZero
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.TensPos
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
open GlobalTheory.PsiScalUnit

theorem GlobalTheory.Mum.TensPos.val_mem (P : PolAV (Spec (CommRingCat.of R))) (z : (TK R).left) {J : ((TK R).left ⟶ P.A.left) → P.L.ι}
    (hJ : ∀ p : Spec (CommRingCat.of R) ⟶ P.A.left, p ≫ P.A.hom = 𝟙 _ → p (closedPoint R) ∈ P.L.U (J (jK R ≫ p)))
    (c : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ P.A) (e : ℤ)
    (t : LB.Gen (LB.LinComb P.L (K := PUnit) (fun _ => c.left) (fun _ => e))) :
    val t (toUnit (TK R)).left z J ∈ unitsS z := by sorry
