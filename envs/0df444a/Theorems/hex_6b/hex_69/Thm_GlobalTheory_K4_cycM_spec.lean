-- Prove2me | Theorems.hex_6b.hex_69.Thm_GlobalTheory_K4_cycM_spec
-- name    : GlobalTheory.K4.cycM_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T16:31:22.326958+00:00
-- url     : https://prove2.me/theorems/6b6977dd-e240-58df-b3b8-43c3dba07044
-- title:
--   K4: cyc M spec
-- statement:
--   The K4 construction uses the cyc M spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CycMOfNot.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/CycMOfNot.lean#L65-L71

import Mathlib
import Definitions.hex_2a.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AdmissibleTwistIffAdmissibleUntwisted
import Definitions.hex_85.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CycMOfNot
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open Filter
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV
open GlobalTheory GlobalTheory.K4
open GlobalTheory.KZ GlobalTheory.Ord2
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ}

theorem GlobalTheory.K4.cycM_spec (M : ℕ) (s : Ω ≃ₐ[ℚ] Ω)
    (h : ∃ y : (ZMod M)ˣ, ∀ z : Ω, z ^ M = 1 → s z = z ^ (y : ZMod M).val) :
    ∀ z : Ω, z ^ M = 1 → s z = z ^ (cycM M s : ZMod M).val := by sorry
