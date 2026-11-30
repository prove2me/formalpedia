-- Prove2me | Theorems.hex_8a.hex_38.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_eval_fib
-- name    : Formalism.L2.Geo.WeylPolynomialAlgebra.eval_fib
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:08:10.263295+00:00
-- url     : https://prove2.me/theorems/8a38ead6-4aec-5bf3-9ccb-554fc5986779
-- title:
--   Weyl Polynomial Algebra: eval fib
-- statement:
--   The Weyl Polynomial Algebra construction uses the eval fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L388-L390
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L388-L390

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
open Formalism Formalism.L2 Formalism.L2.Geo
open Formalism.L2.Geo.WeylPolynomialAlgebra
open Formalism.ShimuraLimitIdentity (Pol)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem Formalism.L2.Geo.WeylPolynomialAlgebra.eval_fib (j : ℕ) (v : Ψ × Fin N → ℝ) :
    eval v (∏ t ∈ idxS Ψ N j, ell t : Pol Ψ N) = ∏ t ∈ idxS Ψ N j, (v (t.1, t.2.1) - v (t.1, t.2.2)) := by sorry
