-- Prove2me | Theorems.hex_48.hex_e0.Thm_ActuarialValuation_ipCompound_PGF_composition
-- name    : ActuarialValuation.ipCompound_PGF_composition
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:10:30.098811+00:00
-- url     : https://prove2.me/theorems/48e083fc-655b-4683-9225-dc3492b7400d
-- title:
--   Probability generating functions, mass normalisation and zero atoms: ipCompound_PGF_composition
-- statement:
--   Correctly interchange nonnegative infinite frequency and severity sums. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   g_k=\sum_{n=0}^{\infty}p_n(f^{*n})_k,\quad g_0=G_N(f_0)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 22. Harry H. Panjer (1981), Recursive Evaluation of a Family of Compound Distributions, https://doi.org/10.1017/S0515036100006796; Sundt and Jewell (1981), Further Results, https://doi.org/10.1017/S0515036100006802; Promislow (2015), Fundamentals of Actuarial Mathematics, chapter 21. Parent topic: Poisson and geometric count laws, infinite frequency-severity convolution, analytic probability generating functions and corrected aggregate recursions. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.casact.org/abstract/recursive-evaluation-family-compound-distributions

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_9f.hex_42.Def_actuarial_ipCountPGF
import Definitions.hex_e7.hex_b9.Def_actuarial_ipSeverityPGF
import Definitions.hex_c4.hex_99.Def_actuarial_ipCompoundPGF

namespace ActuarialValuation

theorem ipCompound_PGF_composition (p f : ℕ → ℝ) (z : ℝ) (hp : ∀ n, 0≤p n) (hf : ∀ n, 0≤f n) (hn : (∑' n : ℕ, p n)=1) (hs : (∑' n : ℕ, f n)=1) (hz0 : 0≤z) (hz1 : z≤1) : ipCompoundPGF p f z=ipCountPGF p (ipSeverityPGF f z) := by sorry

end ActuarialValuation
