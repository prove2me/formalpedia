-- Prove2me | Theorems.hex_cb.hex_41.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SemisimplificationConstituents_repK_eq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.repK_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:39:54.570898+00:00
-- url     : https://prove2.me/theorems/cb413cfe-7e3c-5993-bdfa-eea68277afeb
-- title:
--   Semisimplification Constituents: rep K eq
-- statement:
--   The Semisimplification Constituents construction uses the rep K eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/SemisimplificationConstituents.lean#L69-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/NonGaloisCusps/SemisimplificationConstituents.lean#L69-L70

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_cf.hex_37.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SemisimplificationConstituents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
variable (D : D7) (i : D.nd.Loc)

theorem GlobalTheory.IndefiniteRowSideFullHecke.SemisimplificationConstituents.repK_eq (r : RepFam D i) (x : D.nd.X i) :
    repK D.nd i r x = matRep (matAlong D i (toK D.nd i) (r x)) := by sorry
