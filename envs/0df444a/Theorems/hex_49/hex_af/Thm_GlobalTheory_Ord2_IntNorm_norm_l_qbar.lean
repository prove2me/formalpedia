-- Prove2me | Theorems.hex_49.hex_af.Thm_GlobalTheory_Ord2_IntNorm_norm_l_qbar
-- name    : GlobalTheory.Ord2.IntNorm.norm_l_qbar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T13:23:53.542067+00:00
-- url     : https://prove2.me/theorems/49af1025-ad0b-59d5-aa09-93fc4376d61d
-- title:
--   Int Norm: norm l qbar
-- statement:
--   The Int Norm construction uses the norm l qbar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NotCongruentZeroIntCastMulPrimePow.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NotCongruentZeroIntCastMulPrimePow.lean#L14-L16

import Mathlib
import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_cc.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NotCongruentZeroIntCastMulPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.IntNorm

theorem GlobalTheory.Ord2.IntNorm.norm_l_qbar (l : ℕ) [Fact l.Prime] : ‖((l : ℕ) : Qbar l)‖ = (l : ℝ)⁻¹ := by sorry
