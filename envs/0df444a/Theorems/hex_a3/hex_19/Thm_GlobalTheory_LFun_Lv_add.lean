-- Prove2me | Theorems.hex_a3.hex_19.Thm_GlobalTheory_LFun_Lv_add
-- name    : GlobalTheory.LFun.Lv_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:43:47.869138+00:00
-- url     : https://prove2.me/theorems/a3199a25-d721-5966-845a-0171ecf3c6f8
-- title:
--   LFun: Lv add
-- statement:
--   The LFun construction uses the Lv add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L364-L365
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/NormEulerPolySubOneLe.lean#L364-L365

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open NumberField IsDedekindDomain
open Formalism.L2.Host (HChar aboveF)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LFun.Lv_add (c c' : Fam E) (v : HeightOneSpectrum (𝓞 F)) (s : ℂ) : Lv (c + c') v s = Lv c v s * Lv c' v s := by sorry
