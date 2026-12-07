-- Prove2me | Theorems.hex_92.hex_85.Thm_GlobalTheory_T_lubin_tate_iterate_eventually_zero
-- name    : GlobalTheory.T.lubin_tate_iterate_eventually_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:03:05.331985+00:00
-- url     : https://prove2.me/theorems/928570dc-e82d-5825-9c74-f7395794aa91
-- title:
--   T: lubin tate iterate eventually zero
-- statement:
--   The T construction uses the lubin tate iterate eventually zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateIterateEventuallyZeroStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateIterateEventuallyZeroStatement.lean#L11-L15

import Mathlib
import Definitions.hex_a9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateEventuallyZero
import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_51.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateEventuallyZeroStatement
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

theorem GlobalTheory.T.lubin_tate_iterate_eventually_zero : ∀ {B : Type} [CommRing B] {S : Subring B} {F : ℕ → Ideal B} {ϖ : B} {C : Type} [NormedField C] [IsUltrametricDist C], PerEnv S F ϖ → ∀ (ϖ' : B), ϖ * ϖ' = 1 →
    ∀ (θ : B →+* C), (∀ x, θ x = 0 ↔ x ∈ F 1) → (∀ s ∈ S, ‖θ s‖ ≤ 1) → ‖θ ϖ‖ < 1 → ∀ (q : ℕ), 2 ≤ q →
    ∀ Q ∈ S, (∃ M : ℕ, 0 < M ∧ Near S ϖ (F 1) 1 (Q ^ M)) →
      Tends S F ϖ (fun n => ϖ' ^ n * ltIter ϖ q n Q) 0 → ∃ n, ltIter ϖ q n Q = 0 := by sorry
