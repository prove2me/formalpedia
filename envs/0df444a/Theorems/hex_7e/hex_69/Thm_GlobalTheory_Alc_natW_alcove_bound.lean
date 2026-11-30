-- Prove2me | Theorems.hex_7e.hex_69.Thm_GlobalTheory_Alc_natW_alcove_bound
-- name    : GlobalTheory.Alc.natW_alcove_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:11:10.862607+00:00
-- url     : https://prove2.me/theorems/7e695e50-27f5-571e-9216-ab5ba85f9647
-- title:
--   Alc: nat W alcove bound
-- statement:
--   The Alc construction uses the nat W alcove bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeylModuleSimpleClosedLowestAlcove.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeylModuleSimpleClosedLowestAlcove.lean#L12-L31

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_9f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsRowOperatorStableDualWeylAndGLSubmodulesStatement
import Definitions.hex_75.hex_87.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HighestWeightVectorMemOfLtStableDualWeylStatement
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_d7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylModuleSimpleClosedLowestAlcove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.Alc

theorem GlobalTheory.Alc.natW_alcove_bound (p : ℕ) (N : ℕ) (lam : DomWeight N)
    (hl : ∀ i j : Fin N, i < j → lam.w i - lam.w j + ((j : ℕ) - (i : ℕ) : ℤ) ≤ (p : ℤ)) :
    ∀ h : 0 < N, lam.natW ⟨N - 1, by omega⟩ = 0 ∧ lam.natW ⟨0, h⟩ + (N - 1) ≤ p := by sorry
