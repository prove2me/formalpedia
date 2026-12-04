-- Prove2me | Theorems.hex_49.hex_ef.Thm_GlobalTheory_ArcQ_FrLin_isoMaps_smul
-- name    : GlobalTheory.ArcQ.FrLin.isoMaps_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:37:01.101114+00:00
-- url     : https://prove2.me/theorems/49ef394b-87fe-537d-b7f0-56d1d503ce0d
-- title:
--   Fr Lin: iso Maps smul
-- statement:
--   The Fr Lin construction uses the iso Maps smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcFrameChangeByConstants.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcFrameChangeByConstants.lean#L46-L52

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_a4.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ScaledBaseChangeFibreSectionCalculus
import Definitions.hex_f6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArc
import Definitions.hex_45.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieComb
import Definitions.hex_9d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueThetaOf
import Definitions.hex_b7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcFrameChangeByConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.FrLin
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
variable {R : Type} [CommRing R] {X Z : Scheme.{0}}

theorem GlobalTheory.ArcQ.FrLin.isoMaps_smul (p : X ⟶ Sp R) (a : R) {L M : LB X} {w : LB.Iso L M} {s : LB.Sec L} {s' : LB.Sec M}
    (h : IsoMaps w s s') : IsoMaps w (smulSec p a s) (smulSec p a s') := by sorry
