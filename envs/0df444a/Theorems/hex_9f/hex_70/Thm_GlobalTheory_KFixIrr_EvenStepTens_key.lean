-- Prove2me | Theorems.hex_9f.hex_70.Thm_GlobalTheory_KFixIrr_EvenStepTens_key
-- name    : GlobalTheory.KFixIrr.EvenStepTens.key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:54:25.812726+00:00
-- url     : https://prove2.me/theorems/9f70e887-f96e-55c2-8948-3df643d97ed0
-- title:
--   Even Step Tens: key
-- statement:
--   The Even Step Tens construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L75-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFixedDegreeFiltrationStepUp.lean#L75-L135

import Mathlib
import Definitions.hex_8f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemDegLE
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterPartTensorSpan
import Definitions.hex_c8.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionHomogeneousEigenvectorStatement
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC
import Definitions.hex_51.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFixedDegreeFiltrationStepUp
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.RealLift MvPolynomial
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.EvenStepTens
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q R S : ℕ}

theorem GlobalTheory.KFixIrr.EvenStepTens.key (c : ι → ℚ) (m : ℕ) (d : ι → ℕ) (hd : ∑ w, d w ≤ m) (g₀ : ι → Formalism.BasicNotions.TH.Pol P Q R S)
    (hg₀ : ∀ w, g₀ w ≠ 0 ∧ g₀ w ∈ homog (Ln P Q R S) (d w) ∧ g₀ w ∈ chiOne P Q R S (c w))
    (e : ι → ℕ) (he : ∑ w, e w ≤ m + 2) (h : ι → Formalism.BasicNotions.TH.Pol P Q R S)
    (hh : ∀ w, h w ∈ homog (Ln P Q R S) (e w) ∧ h w ∈ chiOne P Q R S (c w)) :
    PiTensorProduct.tprod ℂ h ∈ tgt ι P Q R S c m := by sorry
