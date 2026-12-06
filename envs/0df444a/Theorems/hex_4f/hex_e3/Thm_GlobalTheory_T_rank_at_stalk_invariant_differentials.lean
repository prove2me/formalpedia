-- Prove2me | Theorems.hex_4f.hex_e3.Thm_GlobalTheory_T_rank_at_stalk_invariant_differentials
-- name    : GlobalTheory.T.rank_at_stalk_invariant_differentials
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:00:05.026064+00:00
-- url     : https://prove2.me/theorems/4fe38536-3e46-510d-8ef8-36ca2a5b4b58
-- title:
--   T: rank at stalk invariant differentials
-- statement:
--   The T construction uses the rank at stalk invariant differentials property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankAtStalkInvariantDifferentialsStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankAtStalkInvariantDifferentialsStatement.lean#L12-L13

import Mathlib
import Definitions.hex_97.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankAtStalkInvariantDifferentials
import Mathlib
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupSche
import Definitions.hex_e5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveOfLocalBasis
import Definitions.hex_14.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankAtStalkInvariantDifferentialsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rank_at_stalk_invariant_differentials : ∀ (O : Type) [CommRing O] (A : Over (Sp O)) [GrpObj A] (d : ℕ), GlobalTheory.VB.IsVB (GlobalTheory.LieVB.omega A) d → ∀ p : PrimeSpectrum O, Module.rankAtStalk (R := O) (GlobalTheory.SqZeroPt.Wmod A) p = d := by sorry
