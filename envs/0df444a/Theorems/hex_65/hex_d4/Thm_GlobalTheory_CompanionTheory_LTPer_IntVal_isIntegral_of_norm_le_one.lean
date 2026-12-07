-- Prove2me | Theorems.hex_65.hex_d4.Thm_GlobalTheory_CompanionTheory_LTPer_IntVal_isIntegral_of_norm_le_one
-- name    : GlobalTheory.CompanionTheory.LTPer.IntVal.isIntegral_of_norm_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:22:22.294437+00:00
-- url     : https://prove2.me/theorems/65d4d83d-27c9-5f33-ae19-59e63dbd69a4
-- title:
--   Int Val: is Integral of norm le one
-- statement:
--   The Int Val construction uses the is Integral of norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterValuesIntegral.lean#L14-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterValuesIntegral.lean#L14-L26

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterValuesIntegral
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer GlobalTheory.CompanionTheory.LTPer.IntVal
open Polynomial
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CompanionTheory.LTPer.IntVal.isIntegral_of_norm_le_one (z : Om l) (h : ‖z‖ ≤ 1) : IsIntegral ℤ_[l] z := by sorry
