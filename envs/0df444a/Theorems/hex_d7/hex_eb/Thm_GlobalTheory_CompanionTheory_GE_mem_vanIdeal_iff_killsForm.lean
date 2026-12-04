-- Prove2me | Theorems.hex_d7.hex_eb.Thm_GlobalTheory_CompanionTheory_GE_mem_vanIdeal_iff_killsForm
-- name    : GlobalTheory.CompanionTheory.GE.mem_vanIdeal_iff_killsForm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:04:07.628817+00:00
-- url     : https://prove2.me/theorems/d7ebda8e-c055-539f-a82c-15cae75da41b
-- title:
--   GE: mem van Ideal iff kills Form
-- statement:
--   The GE construction uses the mem van Ideal iff kills Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemVanishingIdealIffKillsForm.lean#L96-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemVanishingIdealIffKillsForm.lean#L96-L107

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_dd.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemVanishingIdealIffKillsForm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE

theorem GlobalTheory.CompanionTheory.GE.mem_vanIdeal_iff_killsForm {R : Type} [CommRing R] {N : ℕ} {Y : Scheme.{0}}
    (φ : Y ⟶ PSpace R N) (n : ℕ) (f : MvPolynomial (Fin (N + 1)) R) (hf : f.IsHomogeneous n) :
    f ∈ vanIdeal φ ↔ KillsForm φ n f hf := by sorry
