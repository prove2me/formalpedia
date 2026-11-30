-- Prove2me | Theorems.hex_8a.hex_8e.Thm_Formalism_L2_Geo_BlockVandermondeForms_dS_apply
-- name    : Formalism.L2.Geo.BlockVandermondeForms.dS_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:00:33.302294+00:00
-- url     : https://prove2.me/theorems/8a8e7035-29e4-5507-bccb-4c1be35a846e
-- title:
--   Block Vandermonde Forms: d S apply
-- statement:
--   The Block Vandermonde Forms construction uses the d S apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/BlockVandermondeForms.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/BlockVandermondeForms.lean#L18-L23

import Definitions.hex_4b.hex_18.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_FlagIntegralKillsPowerSums
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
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
open Formalism.L2.Geo.BlockVandermondeForms
open Formalism.ShimuraLimitIdentity (Pol psumAt)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}

theorem Formalism.L2.Geo.BlockVandermondeForms.dS_apply (τ : Ψ) (S : Finset (Fin N)) (P : Pol Ψ N) : dS τ S P = ∑ i ∈ S, pderiv (τ, i) P := by sorry
