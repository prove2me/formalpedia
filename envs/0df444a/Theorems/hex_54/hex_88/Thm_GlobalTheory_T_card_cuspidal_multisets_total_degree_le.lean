-- Prove2me | Theorems.hex_54.hex_88.Thm_GlobalTheory_T_card_cuspidal_multisets_total_degree_le
-- name    : GlobalTheory.T.card_cuspidal_multisets_total_degree_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:24:34.276237+00:00
-- url     : https://prove2.me/theorems/548880fb-3f75-5056-b9d2-4275d307136b
-- title:
--   T: card cuspidal multisets total degree le
-- statement:
--   The T construction uses the card cuspidal multisets total degree le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCuspidalMultisetsTotalDegreeLeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCuspidalMultisetsTotalDegreeLeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCuspidalMultisetsTotalDegreeLe
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_68.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCuspidalMultisetsTotalDegreeLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.Published Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_cuspidal_multisets_total_degree_le : ∀ (g : ℕ) [Fact g.Prime] (n : ℕ), 0 < n → ∀ S : Finset (Multiset (Pc g)), (∀ M ∈ S, (M.map fun p => p.1).sum = n ∧ ∀ p ∈ M, IsCusp p.2) → S.card ≤ g ^ n - g ^ (n - 1) := by sorry
