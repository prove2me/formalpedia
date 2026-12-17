-- Prove2me | Theorems.hex_51.hex_43.Thm_PositivityTheory_HtPt_Twexists_exists_genPt
-- name    : PositivityTheory.HtPt.Twexists.exists_genPt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:00:58.024631+00:00
-- url     : https://prove2.me/theorems/5143d314-5ebc-5958-8c95-7aa7bbd70a66
-- title:
--   Twexists: exists gen Pt
-- statement:
--   The Twexists construction uses the exists gen Pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twexists.lean#L93-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Twexists.lean#L93-L118

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_1d.hex_60.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HTChartExists
import Definitions.hex_e4.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TwoWeightEqOneAddRoot
import Definitions.hex_17.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionEmbeddingGeometricPoints
import Definitions.hex_c9.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowFlatLocallyQuasiFinite
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_39.hex_5d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twexists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twexists
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.Tors ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj

theorem PositivityTheory.HtPt.Twexists.exists_genPt {R : Type} [CommRing R] [IsDomain R] [IsAlgClosed (FractionRing R)]
    (A : Over (Spec (CommRingCat.of R))) [LocallyQuasiFinite A.hom] [LocallyOfFiniteType A.hom] (g : A.left)
    (hg : (A.hom g).asIdeal = ⊥) :
    ∃ (c : genPt R ⟶ A) (u : Spec (CommRingCat.of (FractionRing R))), c.left u = g := by sorry
