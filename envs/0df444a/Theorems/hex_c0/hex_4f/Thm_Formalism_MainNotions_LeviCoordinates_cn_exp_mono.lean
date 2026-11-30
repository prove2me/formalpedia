-- Prove2me | Theorems.hex_c0.hex_4f.Thm_Formalism_MainNotions_LeviCoordinates_cn_exp_mono
-- name    : Formalism.MainNotions.LeviCoordinates.cn_exp_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:53:04.436301+00:00
-- url     : https://prove2.me/theorems/c04f5311-bbd0-5ae7-b7c8-837067eab099
-- title:
--   Levi Coordinates: cn exp mono
-- statement:
--   The Levi Coordinates construction uses the cn exp mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/TheoremCountStatementOfGeometry.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/TheoremCountStatementOfGeometry.lean#L38-L43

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

theorem Formalism.MainNotions.LeviCoordinates.cn_exp_mono (X : CData) {c₁ c₂ : ℝ} (h : c₁ ≤ c₂) :
    Real.exp (-(c₂ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) ≤
      Real.exp (-(c₁ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) := by sorry
