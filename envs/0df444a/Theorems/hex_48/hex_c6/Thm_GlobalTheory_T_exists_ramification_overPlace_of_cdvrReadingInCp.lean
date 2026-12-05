-- Prove2me | Theorems.hex_48.hex_c6.Thm_GlobalTheory_T_exists_ramification_overPlace_of_cdvrReadingInCp
-- name    : GlobalTheory.T.exists_ramification_overPlace_of_cdvrReadingInCp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:47:03.082338+00:00
-- url     : https://prove2.me/theorems/48c6053b-b617-5bda-8fb6-228bd40c0d0d
-- title:
--   T: exists ramification over Place of cdvr Reading In Cp
-- statement:
--   The T construction uses the exists ramification over Place of cdvr Reading In Cp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRamificationOverPlaceOfCdvrReadingInCpStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsRamificationOverPlaceOfCdvrReadingInCpStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRamificationOverPlaceOfCdvrReadingInCp
import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_85.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckePrimeDetection
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRamificationOverPlaceOfCdvrReadingInCpStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_ramification_overPlace_of_cdvrReadingInCp : ∀ (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ_[p]) (T : CDVR) (io : F →+* T.Fr) (k : T.Fr →+* ℂ_[p]), IsReading φ T io k → ∃ e : ℕ, OverLa (placeAt φ) T.V io e := by sorry
