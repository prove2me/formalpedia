-- Prove2me | Theorems.hex_d1.hex_5d.Thm_GlobalTheory_LKDefTerm_termAt_eq
-- name    : GlobalTheory.LKDefTerm.termAt_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:32:26.265486+00:00
-- url     : https://prove2.me/theorems/d15dd856-3cec-5731-a550-c0755caede8d
-- title:
--   LKDef Term: term At eq
-- statement:
--   The LKDef Term construction uses the term At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzTermEqDefinitePairOfLocalIsometry.lean#L141-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzTermEqDefinitePairOfLocalIsometry.lean#L141-L179

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagHermitianTrivialOfSumFourSquares
import Definitions.hex_da.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCentralizerComm
import Definitions.hex_55.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairTermEqPointSumAnyTrivialisationStatement
import Definitions.hex_6b.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzTermEqDefinitePairOfLocalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKDef GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKDefTerm
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}

theorem GlobalTheory.LKDefTerm.termAt_eq (P : Pair G) (Q : DPair G) (hγ : P.γ = Q.γ) (hc : P.c = Q.c) (x u : (AfP p ⊗[ℚ] G.C)ˣ)
    (t : (AfP p)ˣ) (hx : Triv G (AfP p) Q.β x t) (hx' : Triv G (AfP p) P.β (x * u⁻¹) t)
    (hu : (u : AfP p ⊗[ℚ] G.C) * inC G (AfP p) (Q.γ : G.C) = inC G (AfP p) (Q.γ : G.C) * u)
    (Kf : Subgroup G.GAf) (f : G.GAf → ℂ) (r : ℕ) (K : Subgroup (Gr G r)) (φ : Gr G r → ℂ) (δ z : Gr G r) :
    P.termAt Kf f r K φ (x * u⁻¹) t hx' δ z = Q.termAt Kf f r K φ x t hx δ z := by sorry
