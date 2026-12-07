-- Prove2me | Theorems.hex_b4.hex_ff.Thm_GlobalTheory_CompanionTheory_LTPer_thq_pow_sub
-- name    : GlobalTheory.CompanionTheory.LTPer.thq_pow_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:08.933004+00:00
-- url     : https://prove2.me/theorems/b4ff2b48-ab98-5b2d-b23b-13a0bf2f9f55
-- title:
--   LTPer: thq pow sub
-- statement:
--   The LTPer construction uses the thq pow sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateTorsionApproximation.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateTorsionApproximation.lean#L17-L37

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_87.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateTorsionApproximation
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LTPer
variable {C : Type} [NormedField C] [IsUltrametricDist C]

theorem GlobalTheory.CompanionTheory.LTPer.thq_pow_sub (b d : C) (hb : ‖b‖ ≤ 1) (hbd : ‖b + d‖ ≤ 1) (m : ℕ) :
    ∃ e : C, ‖e‖ ≤ ‖d‖ ∧ (b + d) ^ (m + 1) - b ^ (m + 1) = d * (((m + 1 : ℕ) : C) * b ^ m + e) := by sorry
