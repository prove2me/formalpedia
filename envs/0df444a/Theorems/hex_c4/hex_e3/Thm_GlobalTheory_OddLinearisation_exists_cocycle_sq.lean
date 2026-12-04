-- Prove2me | Theorems.hex_c4.hex_e3.Thm_GlobalTheory_OddLinearisation_exists_cocycle_sq
-- name    : GlobalTheory.OddLinearisation.exists_cocycle_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:45:16.109729+00:00
-- url     : https://prove2.me/theorems/c4e37384-d701-5400-968f-b52279d1c58e
-- title:
--   Odd Linearisation: exists cocycle sq
-- statement:
--   The Odd Linearisation construction uses the exists cocycle sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SymAndLinearisationOdd.lean#L254-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/SymAndLinearisationOdd.lean#L254-L332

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
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm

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
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A] {M : LB A.left}

theorem GlobalTheory.OddLinearisation.exists_cocycle_sq (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme A) (hM : M.IsLB) {C : Type} [CommGroup C]
    (i d : C →* (𝟙_ (Over S) ⟶ A)) (hd : ∀ c, d c * d c = i c)
    (ν : LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 _, ((𝟙 A)⁻¹).left] ![1, -1])) (hν : ν.IsGen)
    (f : ∀ c, LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 _, transl (d c)] ![1, -1])) (hf : ∀ c, (f c).IsGen)
    (comm : ∀ c c' (r : A.left ⟶ A.left) (y : A.left) (J), Good M y J →
      val (f c) r y J * val (f c') (r ≫ transl (d c)) y J = val (f c') r y J * val (f c) (r ≫ transl (d c')) y J) :
    ∃ u : ∀ c, LB.Gen (LB.LinComb M (K := Fin 2) ![𝟙 A.left, transl (i c)] ![1, -1]),
      (∀ c, (u c).IsGen) ∧ ∀ c c', LB.Gen.Corr M _ _ _ _ (u (c * c'))
        (LB.mulGen M _ _ _ _ (u c) (LB.pullGen M _ _ (u c') (transl (i c)))) := by sorry
