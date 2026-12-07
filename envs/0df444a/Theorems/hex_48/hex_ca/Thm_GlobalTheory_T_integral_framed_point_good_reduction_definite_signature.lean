-- Prove2me | Theorems.hex_48.hex_ca.Thm_GlobalTheory_T_integral_framed_point_good_reduction_definite_signature
-- name    : GlobalTheory.T.integral_framed_point_good_reduction_definite_signature
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:11:18.574334+00:00
-- url     : https://prove2.me/theorems/48caf268-effa-5308-a340-620b5f783dfa
-- title:
--   T: integral framed point good reduction definite signature
-- statement:
--   The T construction uses the integral framed point good reduction definite signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralFramedPointGoodReductionDefiniteSignaturStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralFramedPointGoodReductionDefiniteSignaturStatement.lean#L10-L11

import Mathlib
import Definitions.hex_fa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFramedPointGoodReductionDefiniteSignatur
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFramedPointGoodReductionDefiniteSignaturStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ArcQ GlobalTheory.Frames GlobalTheory.Reg GlobalTheory.GoodPts GlobalTheory.GoodTransfer
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_framed_point_good_reduction_definite_signature : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), Dw.q = 0 → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io), Good y := by sorry
