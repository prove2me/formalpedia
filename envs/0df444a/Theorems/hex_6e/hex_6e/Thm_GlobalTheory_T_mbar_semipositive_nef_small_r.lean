-- Prove2me | Theorems.hex_6e.hex_6e.Thm_GlobalTheory_T_mbar_semipositive_nef_small_r
-- name    : GlobalTheory.T.mbar_semipositive_nef_small_r
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T07:41:47.348908+00:00
-- url     : https://prove2.me/theorems/6e6ebef6-d434-5683-b46d-5d2eed058478
-- title:
--   T: mbar semipositive nef small r
-- statement:
--   The T construction uses the mbar semipositive nef small r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarSemipositiveNefSmallRStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarSemipositiveNefSmallRStatement.lean#L11-L12

import Mathlib
import Definitions.hex_eb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSemipositiveNefSmallR
import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_5a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSemipositiveNefSmallRStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mbar_semipositive_nef_small_r : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → RegSt → ∀ (D : D7) (O : Setup D), O.Core → 2 < D.R.f * (O.N - 1) → ∀ (u : D.what₂.Tau → Fin O.N → ℝ) (g : ℝ), IsRat O.Y u → WeightThresholdDefs.WeightHyp O.Y u g → ∀ᶠ r : ℚ in 𝓝[>] 0, ∀ k : O.s.Comp, (O.Mb (WeightThresholdDefs.bigB0 O.Y u g) u r k).SemiPos ∧ (O.Mb (WeightThresholdDefs.bigB0 O.Y u g) u r k).NefFib := by sorry
