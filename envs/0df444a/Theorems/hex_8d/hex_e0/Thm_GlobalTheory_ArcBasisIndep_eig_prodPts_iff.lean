-- Prove2me | Theorems.hex_8d.hex_e0.Thm_GlobalTheory_ArcBasisIndep_eig_prodPts_iff
-- name    : GlobalTheory.ArcBasisIndep.eig_prodPts_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:35:07.946044+00:00
-- url     : https://prove2.me/theorems/8de0c800-ddac-5f36-9b0b-6a98a5de8c28
-- title:
--   Arc Basis Indep: eig prod Pts iff
-- statement:
--   The Arc Basis Indep construction uses the eig prod Pts iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ConstantEigenbasisIndependentOfWitness.lean#L299-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ConstantEigenbasisIndependentOfWitness.lean#L299-L310

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstantEigenbasisIndependentOfWitness
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcBasisIndep
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ConstLie GlobalTheory.ArcQ
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Chart hiding spMap spMap_comp
open Matrix
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
variable [IsLocalRing R] [Smooth G.hom] {g : ℕ} {v : Fin g → (epsR R ⟶ G)} (hv : IsLieBasis v)
include hv

theorem GlobalTheory.ArcBasisIndep.eig_prodPts_iff (f : G ⟶ G) [IsMonHom f] (N : Matrix (Fin g) (Fin g) R)
    (hN : ∀ i, IsLieComb (N i) v (v i ≫ f)) (r : R) (z : Fin g → R) :
    ((prodPts z v : epsR R ⟶ G) ≫ f).left = spMap (epsScaleR r) ≫ (prodPts z v : epsR R ⟶ G).left ↔
      z ᵥ* N = r • z := by sorry
