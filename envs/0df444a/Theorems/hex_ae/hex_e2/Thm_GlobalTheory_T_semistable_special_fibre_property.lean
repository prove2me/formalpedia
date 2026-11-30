-- Prove2me | Theorems.hex_ae.hex_e2.Thm_GlobalTheory_T_semistable_special_fibre_property
-- name    : GlobalTheory.T.semistable_special_fibre_property
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:36:32.707621+00:00
-- url     : https://prove2.me/theorems/aee29ff2-f878-4830-b2f4-3320eed9e3e3
-- title:
--   T: semistable special fibre property
-- statement:
--   The T construction uses the semistable special fibre property property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableSpecialFibrePropertyStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SemistableSpecialFibrePropertyStatement.lean#L5-L6

import Mathlib
import Definitions.hex_4c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableSpecialFibreProperty
import Definitions.hex_bb.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SemistableSpecialFibrePropertyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semistable_special_fibre_property : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O), Irreducible ϖ → ∀ (m r : ℕ), 1 ≤ r → r ≤ m → IsReduced ((MvPolynomial (Fin m) O ⧸ Ideal.span {(∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), MvPolynomial.X i) - MvPolynomial.C ϖ}) ⧸ Ideal.span {algebraMap O (MvPolynomial (Fin m) O ⧸ Ideal.span {(∏ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < r), MvPolynomial.X i) - MvPolynomial.C ϖ}) ϖ}) := by sorry
