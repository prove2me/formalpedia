-- Prove2me | Theorems.hex_82.hex_3e.Thm_GlobalTheory_T_mem_vanishing_ideal_iff_kills_form
-- name    : GlobalTheory.T.mem_vanishing_ideal_iff_kills_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:15:02.28717+00:00
-- url     : https://prove2.me/theorems/823ecbf0-2894-5575-8435-7f9aa22c1161
-- title:
--   T: mem vanishing ideal iff kills form
-- statement:
--   The T construction uses the mem vanishing ideal iff kills form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemVanishingIdealIffKillsFormStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemVanishingIdealIffKillsFormStatement.lean#L8-L10

import Mathlib
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_c8.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsFormStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_vanishing_ideal_iff_kills_form : ∀ {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}} (φ : Y ⟶ PSpace R N) (n : ℕ)
    (f : MvPolynomial (Fin (N + 1)) R) (hf : f.IsHomogeneous n), f ∈ vanIdeal φ ↔ KillsForm φ n f hf := by sorry
