-- Prove2me | Theorems.hex_b6.hex_60.Thm_GlobalTheory_CompanionTheory_Colim_val_of_isColim
-- name    : GlobalTheory.CompanionTheory.Colim.val_of_isColim
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:24:46.747015+00:00
-- url     : https://prove2.me/theorems/b6604bb1-e142-4fee-b13e-b92100105e38
-- title:
--   Colim: val of is Colim
-- statement:
--   The Colim construction uses the val of is Colim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AicValOfIsColim.lean#L38-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AicValOfIsColim.lean#L38-L66

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_a2.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AicValOfIsColim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Colim

theorem GlobalTheory.CompanionTheory.Colim.val_of_isColim {A : Type} [CommRing A] (π : A) {G : ℕ → Type} [∀ n, CommRing (G n)] [∀ n, Algebra A (G n)]
    {f : ∀ n, G n →ₐ[A] G (n + 1)} {L : Type} [CommRing L] [Algebra A L] {ι : ∀ n, G n →ₐ[A] L}
    (hc : IsColim f ι) (hV : ∀ n, VALm (algebraMap A (G n) π) (f n : G n →+* G (n + 1))) :
    VAL (algebraMap A L π) := by sorry
