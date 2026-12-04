-- Prove2me | Theorems.hex_b5.hex_4a.Thm_GlobalTheory_T_ideal_principal_element_norm_bound
-- name    : GlobalTheory.T.ideal_principal_element_norm_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:19:57.644838+00:00
-- url     : https://prove2.me/theorems/b54a688b-ec98-5e92-8f77-b0f21956b52f
-- title:
--   T: ideal principal element norm bound
-- statement:
--   The T construction uses the ideal principal element norm bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealPrincipalElementNormBoundStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdealPrincipalElementNormBoundStatement.lean#L9-L10

import Mathlib
import Definitions.hex_a4.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPrincipalElementNormBound
import Mathlib
import Definitions.hex_26.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLatIntVec
import Definitions.hex_dd.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPrincipalElementNormBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.CompanionTheory.SiegelND.Integ.Hua GlobalTheory.CompanionTheory.SiegelND.Integ.Hua.HS
open scoped Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ideal_principal_element_norm_bound : ∀ (E : Type) [Field E] [NumberField E], ∃ C : ℝ, 0 < C ∧ ∀ 𝔞 : Ideal (𝓞 E), 𝔞 ≠ ⊥ → ∃ t ∈ 𝔞, t ≠ 0 ∧ (Ideal.absNorm (Ideal.span {t}) : ℝ) ≤ C * Ideal.absNorm 𝔞 := by sorry
