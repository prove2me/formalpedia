-- Prove2me | Theorems.hex_a8.hex_6d.Thm_Formalism_L2_S_Pv_HaarSubS_hform_crdX
-- name    : Formalism.L2.S.Pv.HaarSubS.hform_crdX
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:47:10.68821+00:00
-- url     : https://prove2.me/theorems/a86d7015-ede6-5f9d-8597-d77b3ef9a4e9
-- title:
--   Haar Sub S: hform crd X
-- statement:
--   The Haar Sub S construction uses the hform crd X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSWire.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HaarSubSWire.lean#L18-L29

import Mathlib
import Definitions.hex_08.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSF
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_fa.hex_95.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NMeasInv
import Definitions.hex_ad.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotNuSigma
import Definitions.hex_21.hex_8c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HaarSubSWire
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.HaarSubS

theorem Formalism.L2.S.Pv.HaarSubS.hform_crdX {D : D7} (X : HidaSetting D) (v w : (VS D).V) :
    X.ιE (Formalism.UG.hform (starRingEnd X.B.I.E) X.B.I.J (crdOf X.B.I X.ιE X.bas v) (crdOf X.B.I X.ιE X.bas w)) =
      (VS D).hT v w := by sorry
