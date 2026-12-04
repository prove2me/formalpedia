-- Prove2me | Theorems.hex_ad.hex_59.Thm_GlobalTheory_CompanionTheory_RgHeSM_qdet_eq_qminor
-- name    : GlobalTheory.CompanionTheory.RgHeSM.qdet_eq_qminor
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:07:23.677537+00:00
-- url     : https://prove2.me/theorems/ad591387-b1e3-5c7e-badd-71ba86ade933
-- title:
--   Rg He SM: qdet eq qminor
-- statement:
--   The Rg He SM construction uses the qdet eq qminor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SuccAboveCastSuccCastSucc.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SuccAboveCastSuccCastSucc.lean#L27-L36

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

theorem GlobalTheory.CompanionTheory.RgHeSM.qdet_eq_qminor {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V) (hE : GlRel E) (r : Fin n → Fin n)
    (hr : Function.Bijective r) (u : ℂ) : qdet E u = qminor E r r u := by sorry
