-- Prove2me | Theorems.hex_72.hex_e2.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_fib_ne_zero
-- name    : Formalism.L2.Geo.WeylPolynomialAlgebra.fib_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:08:15.03886+00:00
-- url     : https://prove2.me/theorems/72e29551-306e-5e36-9ad3-8e018ada9562
-- title:
--   Weyl Polynomial Algebra: fib ne zero
-- statement:
--   The Weyl Polynomial Algebra construction uses the fib ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L377-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L377-L386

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

theorem Formalism.L2.Geo.WeylPolynomialAlgebra.fib_ne_zero (j : ℕ) : (∏ t ∈ idxS Ψ N j, ell t : Pol Ψ N) ≠ 0 := by sorry
