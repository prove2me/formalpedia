-- Prove2me | Theorems.hex_ad.hex_1e.Thm_Formalism_CohomologicalDescent_LP_lp_key
-- name    : Formalism.CohomologicalDescent.LP.lp_key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:30:54.561178+00:00
-- url     : https://prove2.me/theorems/ad1e0726-9429-59d3-a1fd-6ab9fbed2f4b
-- title:
--   LP: lp key
-- statement:
--   The LP construction uses the lp key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightSuccessive.lean#L247-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/HighestWeightSuccessive.lean#L247-L274

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_2e.hex_6f.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_HighestWeightSuccessive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
variable {K N : Type} {q : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup N] [Module K N]
variable {n : ℕ} {D ε : ℕ → Fin q → Fin q → Module.End K N} {B : LinearMap.BilinForm K N}

theorem Formalism.CohomologicalDescent.LP.lp_key (hDom : HWDominant) (H : Tower n D ε B) (j : ℕ) (hj : j < n) (κ : ℕ → Fin q → ℕ)
    (hb : ∀ z ∈ Eig D j κ, ∀ μ : Fin q → K, z ≠ 0 → IsHW (D j) μ z → μ = fun b => (κ j b : K))
    (z : N) (hz : z ∈ Eig D j κ) (hz0 : z ≠ 0) (μ : Fin q → K) (hw : IsHW (D (j + 1)) μ z) :
    ∃ b, (μ = fun a => ((κ j + Pi.single b 1 : Fin q → ℕ) a : K)) ∧ Antitone (κ j + Pi.single b 1) ∧
      casOp (D (j + 1)) z = ((casVal (κ j + Pi.single b 1) : ℤ) : K) • z := by sorry
