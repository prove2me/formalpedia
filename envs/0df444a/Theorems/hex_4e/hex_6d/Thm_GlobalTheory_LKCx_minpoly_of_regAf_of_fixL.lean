-- Prove2me | Theorems.hex_4e.hex_6d.Thm_GlobalTheory_LKCx_minpoly_of_regAf_of_fixL
-- name    : GlobalTheory.LKCx.minpoly_of_regAf_of_fixL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:43:57.89937+00:00
-- url     : https://prove2.me/theorems/4e6d036f-3ff2-5bc0-a92f-c9df14e097ea
-- title:
--   LKCx: minpoly of reg Af of fix L
-- statement:
--   The LKCx construction uses the minpoly of reg Af of fix L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinpolyOfRegAfOfFixL.lean#L13-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinpolyOfRegAfOfFixL.lean#L13-L39

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_46.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHaarMeasureScaling
import Definitions.hex_cc.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacter
import Definitions.hex_34.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularElementSeparableMinpoly
import Definitions.hex_74.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeSignatureOnePreservesPosDefFormStatement
import Definitions.hex_22.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalEqZeroOfSqEqZeroOfPosDefSimilitudeStatement
import Definitions.hex_85.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyEqDegCentralSimpleCommCentraliseStatement
import Definitions.hex_a3.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolySeparableOfNoSqZeroPolynomialImageStatement
import Definitions.hex_b8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyOfRegAfOfFixL
import Theorems.hex_0a.hex_ed.Thm_GlobalTheory_IsLatticeEmb_gram_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical ComplexOrder

theorem GlobalTheory.LKCx.minpoly_of_regAf_of_fixL : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (v : InfinitePlace G.F), sigPosH (G.gram_herm v) = 1 → ∀ (β : G.Cˣ), sh G β = β → (∃ z : (ℝ ⊗[ℚ] G.C)ˣ, Triv G ℝ β z 1) → ∀ (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) β x t) (y : grp G β) (h : G.GAf) (z : PosV G v β), FixL G v β y z.1 → RegAf G (h⁻¹ * toAfF G β x t hx y * h) → (minpoly G.F (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)).natDegree = G.n ∧ (minpoly G.F (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C)).Separable := by sorry
