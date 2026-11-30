-- Prove2me | Theorems.hex_95.hex_fc.Thm_GlobalTheory_LFun_ConjParam_conj_satU
-- name    : GlobalTheory.LFun.ConjParam.conj_satU
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:34:49.692063+00:00
-- url     : https://prove2.me/theorems/95fce315-3d2a-52bd-a27e-ee192f6d5926
-- title:
--   Conj Param: conj sat U
-- statement:
--   The Conj Param construction uses the conj sat U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitarySatakeTransformStarParameterEqOfUnitarisa.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/UnitarySatakeTransformStarParameterEqOfUnitarisa.lean#L55-L66

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_3e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitarySatakeTransformStarParameterEqOfUnitarisa
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.ConjParam
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}

theorem GlobalTheory.LFun.ConjParam.conj_satU {m : ℕ} (ϖ : L) (q : ℕ) (h : GU σ n → ℂ) (α : Fin m → ℂ) :
    starRingEnd ℂ (SatU ϖ q (fun g => starRingEnd ℂ (h g)) α) = SatU ϖ q h fun i => starRingEnd ℂ (α i) := by sorry
