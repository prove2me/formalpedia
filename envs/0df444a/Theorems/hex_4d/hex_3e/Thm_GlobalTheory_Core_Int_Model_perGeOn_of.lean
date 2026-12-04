-- Prove2me | Theorems.hex_4d.hex_3e.Thm_GlobalTheory_Core_Int_Model_perGeOn_of
-- name    : GlobalTheory.Core.Int.Model.perGeOn_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:18:25.006602+00:00
-- url     : https://prove2.me/theorems/4d3e0b0d-d93d-5108-88f8-30793f3b2920
-- title:
--   Model: per Ge On of
-- statement:
--   The Model construction uses the per Ge On of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/AdmissiblePeriodOfPeriodInt.lean#L122-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/AdmissiblePeriodOfPeriodInt.lean#L122-L129

import Mathlib
import Definitions.hex_21.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PerIntOnAmb
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_cc.hex_29.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowF
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumeratorIdealOfAntiInvariantDivisor
import Definitions.hex_47.hex_80.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AdmissiblePeriodOfPeriodInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Int GlobalTheory.Core.Int.Model
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable (D : D7) (u : D.what₂.Word)
variable {D}

theorem GlobalTheory.Core.Int.Model.perGeOn_of {N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V} {w : D.what₂.places.Pl} {s : ℝ}
    (h1 : ColGeOn D u N w s) (h2 : PairInt D u w) :
    PerGeOn D u N w ((D.what₂.places.ramIdx w : ℝ) * (s - vGam D u w)) := by sorry
