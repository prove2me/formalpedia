-- Prove2me | Theorems.hex_cb.hex_5b.Thm_GlobalTheory_T_character_values_integral
-- name    : GlobalTheory.T.character_values_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:47:42.509481+00:00
-- url     : https://prove2.me/theorems/cb5b2399-54c5-5e95-b954-20e2c6563a94
-- title:
--   T: character values integral
-- statement:
--   The T construction uses the character values integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterValuesIntegralStatement.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterValuesIntegralStatement.lean#L11-L14

import Mathlib
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterValuesIntegral
import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_3e.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterValuesIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.character_values_integral : ∀ {l : ℕ} [Fact l.Prime] (K : FinExt l) (χ : ↥(GK K) →* (↥K.1)ˣ),
    Continuous (fun g => (((χ g : (↥K.1)ˣ) : ↥K.1) : Om l)) →
    ∀ g, ∃ a : ↥(OL K), (a : ↥K.1) = ((χ g : (↥K.1)ˣ) : ↥K.1) := by sorry
