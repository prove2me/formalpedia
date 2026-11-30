-- Prove2me | Theorems.hex_b8.hex_3a.Thm_GlobalTheory_HermitianSignatureForms_main
-- name    : GlobalTheory.HermitianSignatureForms.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:14:42.414216+00:00
-- url     : https://prove2.me/theorems/b83a923a-2309-509e-950d-071b0eb16de5
-- title:
--   Hermitian Signature Forms: main
-- statement:
--   The Hermitian Signature Forms construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L303-L333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L303-L333

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HermitianSignatureForms
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.HermitianSignatureForms.main (p : ℕ) [Fact p.Prime] (G : HTGroup p) (hG : IsSimple G) (v : InfinitePlace G.F)
    (hv : sigPosH (G.gram_herm v) = 1) (β : G.Cˣ) (_hβ : sh G (β : G.C) = β)
    (hT : ∃ z : (ℝ ⊗[ℚ] G.C)ˣ, Triv G ℝ (β : G.C) z 1) (z : Fin G.n → ℂ)
    (hz : 0 < (star z ⬝ᵥ herm G v β *ᵥ z).re) :
    ∃ K : ℝ, ∀ y : grp G β, FixL G v β y z → ∀ (w : InfinitePlace G.F) (a b : Fin G.n),
      ‖G.psi w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) a b‖ ≤ K * √((((y : G.Cˣ × ℚˣ).2 : ℚˣ) : ℚ) : ℝ) := by sorry
