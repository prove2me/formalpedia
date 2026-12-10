-- Prove2me | Theorems.hex_7d.hex_96.Thm_GlobalTheory_T_isSplitHeckePrimeOffLevel_of_heckeIndexPlace
-- name    : GlobalTheory.T.isSplitHeckePrimeOffLevel_of_heckeIndexPlace
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T06:21:18.682413+00:00
-- url     : https://prove2.me/theorems/7d96b760-d484-53e2-a715-4756ccfbd118
-- title:
--   T: is Split Hecke Prime Off Level of hecke Index Place
-- statement:
--   The T construction uses the is Split Hecke Prime Off Level of hecke Index Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitHeckePrimeOffLevelOfHeckeIndexPlaceStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsSplitHeckePrimeOffLevelOfHeckeIndexPlaceStatement.lean#L8-L9

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitHeckePrimeOffLevelOfHeckeIndexPlace
import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_dc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitHeckePrimeOffLevelOfHeckeIndexPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.GeoTie
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isSplitHeckePrimeOffLevel_of_heckeIndexPlace : ∀ (D : D7) (T0 : CoreJ D), LawsJ T0 → ∀ (i : D.ntw.Tw) (k : ℕ) (P : PlE D.host), Formalism.MainNotions.IntegralHeckeForms.HkIdx (X := D.ntw) i k P → GlobalTheory.IndefiniteRowSideFullHecke.UnusedSlot39.IsHeckePrime T0.Q.H T0.Q.l P.asIdeal (charAt P) ∧ charAt P ≠ D.ntw.l i := by sorry
