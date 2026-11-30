-- Prove2me | Theorems.hex_9c.hex_1c.Thm_Formalism_MainNotions_LeviCoordinates_cn_nearStep_mono
-- name    : Formalism.MainNotions.LeviCoordinates.cn_nearStep_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:21:52.735142+00:00
-- url     : https://prove2.me/theorems/9c1c44a5-c1fa-56b4-b530-64edd63e3a22
-- title:
--   Levi Coordinates: cn near Step mono
-- statement:
--   The Levi Coordinates construction uses the cn near Step mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/TheoremCountStatementOfGeometry.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/TheoremCountStatementOfGeometry.lean#L51-L56

import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Definitions.hex_ff.hex_dc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_DedekindResidueLeOfAdmitted
import Definitions.hex_f3.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDAll
import Definitions.hex_e3.hex_42.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_NearCountOfLayers
import Definitions.hex_b1.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_TheoremCountStatementOfGeometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cn_nearStep_mono (X : CData) (hDs : 0 ≤ X.Ds) {c₁ c₂ εN : ℝ} (h : c₁ ≤ c₂) {Mod : Set X.I.GA}
    (hP : X.NearStep εN c₂ 1 Mod) : X.NearStep εN c₁ 1 Mod := by sorry
