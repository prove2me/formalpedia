-- Prove2me | Theorems.hex_b4.hex_4b.Thm_GlobalTheory_WmodRank_rankAtStalk_wmod
-- name    : GlobalTheory.WmodRank.rankAtStalk_wmod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:58:23.939753+00:00
-- url     : https://prove2.me/theorems/b44b94e3-6ecf-5489-9c98-d8789840d598
-- title:
--   Wmod Rank: rank At Stalk wmod
-- statement:
--   The Wmod Rank construction uses the rank At Stalk wmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankAtStalkInvariantDifferentials.lean#L11-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RankAtStalkInvariantDifferentials.lean#L11-L94

import Mathlib
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupSche
import Definitions.hex_e5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveOfLocalBasis
import Definitions.hex_97.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankAtStalkInvariantDifferentials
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
open GlobalTheory GlobalTheory.WmodRank

theorem GlobalTheory.WmodRank.rankAtStalk_wmod : ∀ (O : Type) [CommRing O] (A : Over (Sp O)) [GrpObj A] (d : ℕ),
    GlobalTheory.VB.IsVB (GlobalTheory.LieVB.omega A) d → ∀ p : PrimeSpectrum O,
      Module.rankAtStalk (R := O) (GlobalTheory.SqZeroPt.Wmod A) p = d := by sorry
