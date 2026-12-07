-- Prove2me | Theorems.hex_6c.hex_8c.Thm_GlobalTheory_TrueGeo_Adl_abs_ht_sub_ht_with_lg_le
-- name    : GlobalTheory.TrueGeo.Adl.abs_ht_sub_ht_with_lg_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T18:39:34.18379+00:00
-- url     : https://prove2.me/theorems/6c8c1ed3-0a66-5441-b208-f460266583c4
-- title:
--   Adl: abs ht sub ht with lg le
-- statement:
--   The Adl construction uses the abs ht sub ht with lg le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightComparisonLocalGreen.lean#L50-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightComparisonLocalGreen.lean#L50-L95

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_14.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightComparisonLocalGreen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier AlgebraicGeometry CategoryTheory
open GlobalTheory.HtDiff

theorem GlobalTheory.TrueGeo.Adl.abs_ht_sub_ht_with_lg_le {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F}
    (A : Adl C Y) (g : ∀ v : HeightOneSpectrum (𝓞 F), Ext v → AlgPt Y → ℝ) (x : Y.X)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (b : HeightOneSpectrum (𝓞 F) → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hS : ∀ v ∉ S, ∀ e y, A.lg v e y = g v e y) (hb : ∀ v e y, |A.lg v e y - g v e y| ≤ b v)
    (hsum : ∑ v ∈ S, b v ≤ ((A.n : ℕ) : ℝ) * (Module.finrank ℚ F : ℝ) * K) :
    |A.ht x - ({ A with lg := g } : Adl C Y).ht x| ≤ K := by sorry
