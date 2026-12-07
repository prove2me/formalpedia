-- Prove2me | Theorems.hex_a0.hex_98.Thm_GlobalTheory_GradedScale_quotGram_smul
-- name    : GlobalTheory.GradedScale.quotGram_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:29:49.326301+00:00
-- url     : https://prove2.me/theorems/a0988691-af81-501a-be8f-7a85355fa19b
-- title:
--   Graded Scale: quot Gram smul
-- statement:
--   The Graded Scale construction uses the quot Gram smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedLineMetricUnderScaling.lean#L23-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedLineMetricUnderScaling.lean#L23-L38

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalQuadraticRelations
import Definitions.hex_ce.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMetricPullbackIsometric
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
import Definitions.hex_a7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedLineMetricUnderScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.GradedScale
open GlobalTheory.HermFrame
open scoped ComplexOrder

theorem GlobalTheory.GradedScale.quotGram_smul {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] {c : ℂ} (hc : c ≠ 0)
    {G : Matrix (m ⊕ l) (m ⊕ l) ℂ} (hG : IsUnit (subGram G).det) :
    quotGram (c • G) = c • quotGram G := by sorry
