-- Prove2me | Theorems.hex_7f.hex_ad.Thm_GlobalTheory_T_unit_log_lattice_bounded_translate
-- name    : GlobalTheory.T.unit_log_lattice_bounded_translate
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:52:25.326132+00:00
-- url     : https://prove2.me/theorems/7fad454f-2b5b-5062-a532-790fa79aeb89
-- title:
--   T: unit log lattice bounded translate
-- statement:
--   The T construction uses the unit log lattice bounded translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitLogLatticeBoundedTranslateStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/UnitLogLatticeBoundedTranslateStatement.lean#L8-L10

import Mathlib
import Definitions.hex_28.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitLogLatticeBoundedTranslate
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_8f.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitLogLatticeBoundedTranslateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unit_log_lattice_bounded_translate : ∀ (F : Type) [Field F] [NumberField F] (e : ℕ), 0 < e → ∃ C : ℝ, 0 ≤ C ∧ ∀ y : logSpace F, ∃ u : (𝓞 F)ˣ,
    ∀ w, |y w + (e : ℝ) * logEmbedding F (Additive.ofMul u) w| ≤ C := by sorry
