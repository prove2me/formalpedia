-- Prove2me | Theorems.hex_58.hex_00.Thm_PositivityTheory_RgEis_So_sgOne_of_parts
-- name    : PositivityTheory.RgEis.So.sgOne_of_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:14:52.31149+00:00
-- url     : https://prove2.me/theorems/5800de3f-2456-524d-9c1a-87b2e6b4cbbb
-- title:
--   So: sg One of parts
-- statement:
--   The So construction uses the sg One of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SiegelOneDescent/SgOneOfParts.lean#L12-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SiegelOneDescent/SgOneOfParts.lean#L12-L57

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_ac.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_SgOneOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open PositivityTheory PositivityTheory.RgEis PositivityTheory.RgEis.So
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl

theorem PositivityTheory.RgEis.So.sgOne_of_parts (hB : BaseCM) (hE : JEx) (hT : JTop) (hC : JCpt) (hP : JPar) (hI : JIwa) (hR : JRat) (hS : JSec)
    (hCh : JCh) (hM : JMir) (hD : Descend2) (hTw : Twist) (hSc : Scale) (hG : CMGood) (hGT : GrpTop) (hPL : ParLaw)
    (hMG : MirGen) : SgOne := by sorry
