-- Prove2me | Theorems.hex_77.hex_db.Thm_GlobalTheory_Honda_heightTwo_unitTwist
-- name    : GlobalTheory.Honda.heightTwo_unitTwist
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:39:25.364936+00:00
-- url     : https://prove2.me/theorems/77db5912-5620-5371-bd87-ed617d71208b
-- title:
--   Honda: height Two unit Twist
-- statement:
--   The Honda construction uses the height Two unit Twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeightTwoFormalGroupUnramifiedMultiplier.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeightTwoFormalGroupUnramifiedMultiplier.lean#L13-L29

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowersStatement
import Definitions.hex_64.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoHondaTypeFirstCoeffNormEqOneStatement
import Definitions.hex_91.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaTypeReductionToOneTermStatement
import Definitions.hex_a0.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitSolutionTwistedFrobeniusSquareStatement
import Definitions.hex_d3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFunctionalEquationOneTermTypeStatement
import Definitions.hex_64.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoFormalGroupUnramifiedMultiplier
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
open GlobalTheory GlobalTheory.Honda

theorem GlobalTheory.Honda.heightTwo_unitTwist : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
    (l : ℕ) (σ : K →+* K), Unr K l σ → ResAlg K → ∀ (f e : K⟦X⟧), IntLog f e → ∀ w : K,
    CoefLe 1 (Formalism.L2.Th1.C.mulBy f e w) → σ (σ w) = w → ‖σ w - w‖ = 1 →
    (∃ n, n ≤ l ^ 2 ∧ ‖coeff n (Formalism.L2.Th1.C.mulBy f e (l : K))‖ = 1) →
    ∃ ε : K, ‖ε‖ = 1 ∧ CoefLe 1 (e.subst (C ε * ltLog K l)) := by sorry
