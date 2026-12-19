-- Prove2me | Theorems.hex_97.hex_f5.Thm_GlobalTheory_CovHt_Link_approx_semipos_nefFib
-- name    : GlobalTheory.CovHt.Link.approx_semipos_nefFib
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:39:03.22274+00:00
-- url     : https://prove2.me/theorems/97f5b72a-55ea-56b1-9cf3-01ab2934c090
-- title:
--   Link: approx semipos nef Fib
-- statement:
--   The Link construction uses the approx semipos nef Fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarSemipositiveNefSmallR.lean#L96-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MbarSemipositiveNefSmallR.lean#L96-L129

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjInvGradedReferenceLines
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtSubConst
import Definitions.hex_c7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiPolynomialBoundInDirection
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreSizeAndRangeBoundStatement
import Definitions.hex_fe.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeAndArithmeticCompatibilityStatement
import Definitions.hex_b7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOnObjectsStatement
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_eb.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSemipositiveNefSmallR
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
open Formalism.BasicNotions.DV
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.approx_semipos_nefFib : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → RegSt → ∀ (D : D7) (O : Setup D), O.Core → 2 < D.R.f * (O.N - 1) → ∀ (u : D.what₂.Tau → Fin O.N → ℝ) (g : ℝ), IsRat O.Y u → WeightThresholdDefs.WeightHyp O.Y u g → ∀ᶠ r : ℚ in 𝓝[>] 0, ∀ k : O.s.Comp, (O.Mb (WeightThresholdDefs.bigB0 O.Y u g) u r k).SemiPos ∧ (O.Mb (WeightThresholdDefs.bigB0 O.Y u g) u r k).NefFib := by sorry
