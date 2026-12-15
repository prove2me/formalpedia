-- Prove2me | Theorems.hex_96.hex_cb.Thm_Young_Hybrid_smoothGP_mono
-- name    : Young.Hybrid.smoothGP_mono
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:08.554379+00:00
-- url     : https://prove2.me/theorems/96cb57f3-0f6b-5efe-8d99-5ab5c40e60fc
-- title:
--   Monotonicity of the smooth sum in the prime set
-- statement:
--   $S_P \le  S_{P'}$ when $P \subseteq  P'$ on the moduli $q > Q/4$ that $w$ sees.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ConductorSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/ConductorSplit.lean#L119-L138

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

open Finset MeasureTheory
open Young
open Young.Hybrid
open scoped Classical

theorem Young.Hybrid.smoothGP_mono (w : YWeight) {k : ℕ}
    {P P' : (q : ℕ) → DirichletCharacter ℂ (q * k) → Prop} {Q : ℝ} (hQ : 0 < Q)
    (h : ∀ q : ℕ, Q / 4 < q → ∀ ψ, P q ψ → P' q ψ) (T N : ℝ) (α : ℕ × ℕ → ℂ) (t : ℝ) :
    smoothGP w P Q T N α t ≤ smoothGP w P' Q T N α t := by sorry
