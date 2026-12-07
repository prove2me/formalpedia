-- Prove2me | Theorems.hex_49.hex_af.Thm_GlobalTheory_BcUnique_extTrace_fromBlocks_zero
-- name    : GlobalTheory.BcUnique.extTrace_fromBlocks_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:27:47.944017+00:00
-- url     : https://prove2.me/theorems/49af48db-1221-5ab8-b882-dc9559560a16
-- title:
--   Bc Unique: ext Trace from Blocks zero
-- statement:
--   The Bc Unique construction uses the ext Trace from Blocks zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormSplitZero.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottChernFormSplitZero.lean#L15-L22

import Mathlib
import Definitions.hex_fc.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondCountableTopologySphere
import Definitions.hex_1f.hex_02.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_HoloSmooth
import Definitions.hex_c6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottChernFormSplitZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory OnePoint
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real ComplexOrder
open GlobalTheory.HermFrame Filter Topology
open GlobalTheory GlobalTheory.BcUnique

theorem GlobalTheory.BcUnique.extTrace_fromBlocks_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] {r s : ℕ} (S : E → Matrix (Fin r) (Fin r) ℂ) (Q : E → Matrix (Fin s) (Fin s) ℂ) (z : E) :
    extTrace (fun v => fromBlocks (S v) 0 0 (Q v)) z = fun _ _ => 0 := by sorry
