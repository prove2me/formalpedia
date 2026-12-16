-- Prove2me | Theorems.hex_b8.hex_1a.Thm_GlobalTheory_RedTh_finite_balanced_actions
-- name    : GlobalTheory.RedTh.finite_balanced_actions
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:53:56.291865+00:00
-- url     : https://prove2.me/theorems/b81a643c-af5e-512c-8932-fe8bfa550e4b
-- title:
--   Red Th: finite balanced actions
-- statement:
--   The Red Th construction uses the finite balanced actions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteBalancedCmIntegersActionsSiegelReduced.lean#L10-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteBalancedCmIntegersActionsSiegelReduced.lean#L10-L57

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_b3.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedEntriesBoundedSiegelReducedStatement
import Definitions.hex_bd.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraceBoundedOfAevalMonicEqZeroStatement
import Definitions.hex_9c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteBalancedCmIntegersActionsSiegelReduced
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.RedTh

theorem GlobalTheory.RedTh.finite_balanced_actions : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (n : ℕ),
    {ρ : 𝓞 E →+* Matrix (Fin n) (Fin n) ℤ | ∃ (d : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ), IsSiegel d u ∧
      (∀ i, 0 < d i) ∧ ∀ c, ((ρ c).map (Int.cast : ℤ → ℝ))ᵀ * gram d u = gram d u *
        (ρ (H.bar c)).map (Int.cast : ℤ → ℝ)}.Finite := by sorry
