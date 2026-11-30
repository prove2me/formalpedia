-- Prove2me | Theorems.hex_93.hex_35.Thm_PositivityTheory_HtPt_Htat_QuotientDualMap_dualMap_epsMul
-- name    : PositivityTheory.HtPt.Htat.QuotientDualMap.dualMap_epsMul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:47:38.370786+00:00
-- url     : https://prove2.me/theorems/93359760-d542-5d4a-8fb1-00efe0ecdf16
-- title:
--   Quotient Dual Map: dual Map eps Mul
-- statement:
--   The Quotient Dual Map construction uses the dual Map eps Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfLin.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HtatHopfLin.lean#L74-L76

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_cc.hex_7f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HasValues
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_fb.hex_79.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfMul
import Definitions.hex_65.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHopfLin
import Theorems.hex_2d.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_BT_TanLift_dualMap_epsMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.QuotientDualMap
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]
variable {A : Type} [CommRing A] (π : R →+* A)

theorem PositivityTheory.HtPt.Htat.QuotientDualMap.dualMap_epsMul (c : R) :
    (epsMul (π c)).comp (dualMap π) = (dualMap π).comp (epsMul c) := by sorry
