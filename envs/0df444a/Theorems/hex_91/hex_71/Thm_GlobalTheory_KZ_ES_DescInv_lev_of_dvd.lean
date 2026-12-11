-- Prove2me | Theorems.hex_91.hex_71.Thm_GlobalTheory_KZ_ES_DescInv_lev_of_dvd
-- name    : GlobalTheory.KZ.ES.DescInv.lev_of_dvd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T22:49:31.148893+00:00
-- url     : https://prove2.me/theorems/917100c1-c53a-5e0a-8355-c6e43d12868a
-- title:
--   Desc Inv: lev of dvd
-- statement:
--   The Desc Inv construction uses the lev of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelPowPrimeFourthPowerDescent.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLevelPowPrimeFourthPowerDescent.lean#L25-L26

import Mathlib
import Definitions.hex_a3.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiagMod
import Definitions.hex_b6.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassInvariantDescentCoprimeLevelModPowStatement
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelMulPowOfInvariantModPowStatement
import Definitions.hex_b9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLevelPowPrimeFourthPowerDescent
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ GlobalTheory.KZ.ES
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.ES GlobalTheory.KZ.ES.DescInv
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.KZ.ES.DescInv.lev_of_dvd {X : Tower Ω ε} {a b : ℕ} (h : a ∣ b) {f : X.K} (hf : Lev X a f) : Lev X b f := by sorry
