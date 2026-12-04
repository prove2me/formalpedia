-- Prove2me | Theorems.hex_d1.hex_79.Thm_GlobalTheory_OddLinearisation_fibre_lifts
-- name    : GlobalTheory.OddLinearisation.fibre_lifts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:45:47.542084+00:00
-- url     : https://prove2.me/theorems/d17943f9-b607-5532-ba57-2fdf07012f02
-- title:
--   Odd Linearisation: fibre lifts
-- statement:
--   The Odd Linearisation construction uses the fibre lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SymAndLinearisationOdd.lean#L178-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SymAndLinearisationOdd.lean#L178-L223

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SymmetricLiftOddOrderExistsUnique
import Definitions.hex_bd.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LbPowDescendsOfIsotropic
import Definitions.hex_30.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibresStatement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymAndLinearisationOdd
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.OddLinearisation
open KerPow ThetaSplit
variable {S S' : Scheme.{0}} {A : Over S} [GrpObj A] {M : LB A.left} {x : S' ⟶ S}

theorem GlobalTheory.OddLinearisation.fibre_lifts [IsCommMonObj A] [IsLocallyNoetherian S'] (hG : Out.GlobalFnsSt) (hm : Out.MulPullSt)
    (hM : M.IsLB) (P : Out.PolAV S') {φ : P.A.left ⟶ A.left} (hp : IsGrpPullback P.A A x φ) {m : ℕ}
    (hw : LBIso (lbPow P.L (m ^ 2)) (M.pull φ)) :
    (∀ h : 𝟙_ (Over S) ⟶ A, h ^ m = 1 → HasGen M (K := Fin 2) (fun k => φ ≫ ![𝟙 _, transl h] k) ![1, -1]) ∧
    ∀ h h' : 𝟙_ (Over S) ⟶ A, h ^ m = 1 → h' ^ m = 1 →
      ∀ (f : LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 _, transl h] ![1, -1]))
        (f' : LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 _, transl h'] ![1, -1])), f.IsGen → f'.IsGen →
        ∀ (Z : Scheme.{0}) (r : Z ⟶ P.A.left) (z : Z) (J), Good M z J →
          val f (r ≫ φ) z J * val f' ((r ≫ φ) ≫ transl h) z J =
            val f' (r ≫ φ) z J * val f ((r ≫ φ) ≫ transl h') z J := by sorry
