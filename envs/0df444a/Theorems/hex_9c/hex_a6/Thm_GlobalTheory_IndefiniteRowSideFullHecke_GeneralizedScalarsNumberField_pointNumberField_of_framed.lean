-- Prove2me | Theorems.hex_9c.hex_a6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_GeneralizedScalarsNumberField_pointNumberField_of_framed
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField.pointNumberField_of_framed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:02:51.939014+00:00
-- url     : https://prove2.me/theorems/9ca6d814-3c7c-4346-8baf-425b40bf7e79
-- title:
--   Generalized Scalars Number Field: point Number Field of framed
-- statement:
--   The Generalized Scalars Number Field construction uses the point Number Field of framed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/GeneralizedScalarsNumberField.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ExistenceTori/GeneralizedScalarsNumberField.lean#L102-L104

import Mathlib
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_fd.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_GeneralizedScalarsNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.IndefiniteRowSideFullHecke.GeneralizedScalarsNumberField.pointNumberField_of_framed (h : FramedPointNumberField Xo c) : PointNumberField Xo c := by sorry
