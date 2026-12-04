-- Prove2me | Theorems.hex_68.hex_9e.Thm_GlobalTheory_LevelTransport_sval_through
-- name    : GlobalTheory.LevelTransport.sval_through
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:21:18.378964+00:00
-- url     : https://prove2.me/theorems/689e1849-e85b-5f07-907d-9eb4b85f3519
-- title:
--   Level Transport: sval through
-- statement:
--   The Level Transport construction uses the sval through property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcLevelPointTangentVectorTransportIff.lean#L105-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcLevelPointTangentVectorTransportIff.lean#L105-L119

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_d2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLevelPointTangentVectorTransportIff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.LevelTransport
variable {X X' Z Z' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {R : Type} [CommRing R]
variable [IsLocalRing R]
variable {w : LB.Iso L' (L.pull F)} {p : Z ⟶ X} {p' : Z' ⟶ X'} {h : Z' ⟶ Z} {k : ℕ} {a : SecP L' p' k} {t : SecP L p k}

theorem GlobalTheory.LevelTransport.sval_through (hψ : p' ≫ F = h ≫ p)
    (H : ConstFam.SecThrough w (fun _ : Fin 1 => p') (fun _ => p) (fun _ => (k : ℤ)) a t h) (r : Sp R ⟶ Z')
    {j : L.ι} {j' : L'.ι} (hj : ⊤ ≤ ((r ≫ p') ≫ F) ⁻¹ᵁ L.U j) (hj' : ⊤ ≤ (r ≫ p') ⁻¹ᵁ L'.U j') :
    ArcPts.sval t (r ≫ h) j = wv w (r ≫ p') j j' ^ k * ArcPts.sval a r j' := by sorry
