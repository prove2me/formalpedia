-- Prove2me | Theorems.hex_c9.hex_13.Thm_GlobalTheory_ConjDualTwist_isConjDualBy_twist_thetaChar
-- name    : GlobalTheory.ConjDualTwist.isConjDualBy_twist_thetaChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T08:50:44.728695+00:00
-- url     : https://prove2.me/theorems/c91333ba-62bd-5bb2-89c0-cfa901a6b1ea
-- title:
--   Conj Dual Twist: is Conj Dual By twist theta Char
-- statement:
--   The Conj Dual Twist construction uses the is Conj Dual By twist theta Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConjugateDualTwistByTwistOfConjSelfDual.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsConjugateDualTwistByTwistOfConjSelfDual.lean#L34-L44

import Mathlib
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjugateDualTwistByTwistOfConjSelfDual
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory.CuspRep Formalism.L2.Host
open GlobalTheory GlobalTheory.ConjDualTwist
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {m : ℕ}

theorem GlobalTheory.ConjDualTwist.isConjDualBy_twist_thetaChar : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {m : ℕ} {π : GlobalTheory.CuspRep.CuspSub E m}, π.IsCsd → ∀ χ : Formalism.L2.Host.HChar E, GlobalTheory.GalOfCusp.IsConjDualBy (π.twist χ) (χ * (GlobalTheory.ThetaPull.thetaChar χ)⁻¹) := by sorry
