-- Prove2me | Theorems.hex_78.hex_55.Thm_GlobalTheory_HondaFunEq_ltLog_funEq
-- name    : GlobalTheory.HondaFunEq.ltLog_funEq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:26:20.877153+00:00
-- url     : https://prove2.me/theorems/78556d68-a15a-4349-900d-3158a9b59755
-- title:
--   Honda Fun Eq: lt Log fun Eq
-- statement:
--   The Honda Fun Eq construction uses the lt Log fun Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFunctionalEquationOneTermType.lean#L50-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFunctionalEquationOneTermType.lean#L50-L82

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_2d.hex_e8.Def_Formalism_TorsionNormIteration_LubinTateExample
import Definitions.hex_66.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFunctionalEquationOneTermType
import Theorems.hex_87.hex_6c.Thm_Formalism_LT_PadicP_ltLog_funEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HondaFunEq
variable {K : Type} [NormedField K]

theorem GlobalTheory.HondaFunEq.ltLog_funEq [CharZero K] (l : ℕ) (hl : 2 ≤ l) (τ : K →+* K) :
    ltLog K l - (l : K)⁻¹ • (PowerSeries.map τ (ltLog K l)).subst ((X : K⟦X⟧) ^ (l ^ 2)) = X := by sorry
