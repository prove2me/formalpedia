-- Prove2me | Theorems.hex_50.hex_b2.Thm_Formalism_L2_Geo_WeylPolynomialAlgebra_dim_split
-- name    : Formalism.L2.Geo.WeylPolynomialAlgebra.dim_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:08:13.878054+00:00
-- url     : https://prove2.me/theorems/50b27654-a817-5c7b-8993-3a20ec7c39f5
-- title:
--   Weyl Polynomial Algebra: dim split
-- statement:
--   The Weyl Polynomial Algebra construction uses the dim split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L392-L409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean#L392-L409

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

theorem Formalism.L2.Geo.WeylPolynomialAlgebra.dim_split (j : ℕ) (hj : j ≤ N) :
    Formalism.DegreeFormula.dimFl Ψ N = a0n Ψ N j + (idxS Ψ N j).card := by sorry
