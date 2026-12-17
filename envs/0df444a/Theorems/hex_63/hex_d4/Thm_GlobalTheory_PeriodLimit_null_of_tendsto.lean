-- Prove2me | Theorems.hex_63.hex_d4.Thm_GlobalTheory_PeriodLimit_null_of_tendsto
-- name    : GlobalTheory.PeriodLimit.null_of_tendsto
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:04:32.569755+00:00
-- url     : https://prove2.me/theorems/63d40835-4fd6-5fc1-8678-b4462be3b969
-- title:
--   Period Limit: null of tendsto
-- statement:
--   The Period Limit construction uses the null of tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBound.lean#L269-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBound.lean#L269-L288

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartUniformConstantsHalfPolydisc
import Definitions.hex_e0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBound
import Definitions.hex_c5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBound
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscUniformHermitianBound
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.PeriodLimit

theorem GlobalTheory.PeriodLimit.null_of_tendsto {Z : Type} (F : Filter Z) {g : ℕ} (G : Z → Matrix (Fin g) (Fin g) ℂ)
    (R : Z → Matrix (Fin g) (Fin g) ℝ) (d : ℝ)
    (hG : ∀ᶠ z in F, G z = (d : ℂ) • (R z).map Complex.ofReal ∧ (R z).IsSymm) (x : Fin g → ℝ)
    (hx : Tendsto (fun z => R z *ᵥ x) F (𝓝 0)) (w : Fin g → ℂ) :
    Tendsto (fun z => hermForm (G z) (realVec g x) w) F (𝓝 0) ∧
      Tendsto (fun z => hermForm (G z) w (realVec g x)) F (𝓝 0) := by sorry
