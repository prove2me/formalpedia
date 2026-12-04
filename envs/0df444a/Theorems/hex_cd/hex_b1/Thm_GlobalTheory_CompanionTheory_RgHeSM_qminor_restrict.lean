-- Prove2me | Theorems.hex_cd.hex_b1.Thm_GlobalTheory_CompanionTheory_RgHeSM_qminor_restrict
-- name    : GlobalTheory.CompanionTheory.RgHeSM.qminor_restrict
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:06:14.820812+00:00
-- url     : https://prove2.me/theorems/cdb17bd6-eb4b-5ae9-8e05-4809f37de13b
-- title:
--   Rg He SM: qminor restrict
-- statement:
--   The Rg He SM construction uses the qminor restrict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SuccAboveCastSuccCastSucc.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SuccAboveCastSuccCastSucc.lean#L16-L20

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

theorem GlobalTheory.CompanionTheory.RgHeSM.qminor_restrict {n m t : ℕ} (E : Fin n → Fin n → Module.End ℂ V) (ι : Fin m → Fin n)
    (hι : Function.Injective ι) (a b : Fin t → Fin m) (w : ℂ) :
    qminor (fun a b => E (ι a) (ι b)) a b w = qminor E (ι ∘ a) (ι ∘ b) w := by sorry
