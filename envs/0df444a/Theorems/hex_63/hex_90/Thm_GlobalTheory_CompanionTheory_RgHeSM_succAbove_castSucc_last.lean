-- Prove2me | Theorems.hex_63.hex_90.Thm_GlobalTheory_CompanionTheory_RgHeSM_succAbove_castSucc_last
-- name    : GlobalTheory.CompanionTheory.RgHeSM.succAbove_castSucc_last
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T02:08:59.025543+00:00
-- url     : https://prove2.me/theorems/6390c6ba-c328-5057-a4d8-2dbf6e46bcc1
-- title:
--   Rg He SM: succ Above cast Succ last
-- statement:
--   The Rg He SM construction uses the succ Above cast Succ last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SuccAboveCastSuccCastSucc.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SuccAboveCastSuccCastSucc.lean#L42-L45

import Mathlib
import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_ee.hex_84.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmColExp
import Definitions.hex_79.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QmRowExp
import Definitions.hex_de.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SuccAboveCastSuccCastSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgHeSM
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.RgHeSM.succAbove_castSucc_last {N : ℕ} (c : Fin (N + 1)) :
    (Fin.castSucc c).succAbove (Fin.last N) = Fin.last (N + 1) := by sorry
