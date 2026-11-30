-- Prove2me | Theorems.hex_6d.hex_b9.Thm_Formalism_L2_Geo_BlockVandermondeForms_card_smallBlock
-- name    : Formalism.L2.Geo.BlockVandermondeForms.card_smallBlock
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:00:33.133931+00:00
-- url     : https://prove2.me/theorems/6db90e7b-fa3e-53df-9055-fcd82dabb386
-- title:
--   Block Vandermonde Forms: card small Block
-- statement:
--   The Block Vandermonde Forms construction uses the card small Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/BlockVandermondeForms.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/BlockVandermondeForms.lean#L58-L65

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

theorem Formalism.L2.Geo.BlockVandermondeForms.card_smallBlock (N j : ℕ) : (smallBlock N j).card = N - j := by sorry
