-- Prove2me | Theorems.hex_9e.hex_92.Thm_GlobalTheory_HeckeNormPow_norm_val_eq_rpow
-- name    : GlobalTheory.HeckeNormPow.norm_val_eq_rpow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:54:34.867005+00:00
-- url     : https://prove2.me/theorems/9e923a11-5893-55d2-b254-c36574c4fa6a
-- title:
--   Hecke Norm Pow: norm val eq rpow
-- statement:
--   The Hecke Norm Pow construction uses the norm val eq rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterAbsoluteValuePower.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterAbsoluteValuePower.lean#L18-L28

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_05.hex_7c.Def_GroundTheory_GlobalFields_WeilGroups_QuasiCharacterDecomposition
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_fe.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterAbsoluteValuePower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host
noncomputable section
open GlobalTheory GlobalTheory.HeckeNormPow

theorem GlobalTheory.HeckeNormPow.norm_val_eq_rpow : ∀ (K : Type) [Field K] [NumberField K] (χ : HChar K), ∃ s : ℝ,
    ∀ w : HeightOneSpectrum (𝓞 K), ‖((χ.val w : ℂˣ) : ℂ)‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ s := by sorry
