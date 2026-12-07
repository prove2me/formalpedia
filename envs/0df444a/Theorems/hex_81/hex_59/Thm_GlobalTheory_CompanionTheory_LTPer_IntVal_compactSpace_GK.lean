-- Prove2me | Theorems.hex_81.hex_59.Thm_GlobalTheory_CompanionTheory_LTPer_IntVal_compactSpace_GK
-- name    : GlobalTheory.CompanionTheory.LTPer.IntVal.compactSpace_GK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:22:17.725765+00:00
-- url     : https://prove2.me/theorems/8159abd4-f6ff-5adf-9d1d-0ffdf857ea32
-- title:
--   Int Val: compact Space GK
-- statement:
--   The Int Val construction uses the compact Space GK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterValuesIntegral.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterValuesIntegral.lean#L40-L42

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

theorem GlobalTheory.CompanionTheory.LTPer.IntVal.compactSpace_GK (K : FinExt l) : CompactSpace ↥(GK K) := by sorry
