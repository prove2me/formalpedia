-- Prove2me | Theorems.hex_5e.hex_82.Thm_P2M_GlobalTheory_KerJ_CharVal_lamC_mem__ae0e14748f90
-- name    : P2M_GlobalTheory_KerJ_CharVal_lamC_mem__ae0e14748f90
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:53:32.936602+00:00
-- url     : https://prove2.me/theorems/5e8206ec-bfe2-5427-842c-aba6ba3dd61f
-- title:
--   P2 M Global Theory Ker J Char Val lam C mem  ae0e14748f90: P2 M Global Theory Ker J Char Val lam C mem  ae0e14748f90
-- statement:
--   The P2 M Global Theory Ker J Char Val lam C mem  ae0e14748f90 construction uses the P2 M Global Theory Ker J Char Val lam C mem  ae0e14748f90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NrmIdNonneg.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NrmIdNonneg.lean#L9-L11

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_5b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NrmIdNonneg
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.KerJ GlobalTheory.KerJ.CharVal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta NumberField

theorem P2M_GlobalTheory_KerJ_CharVal_lamC_mem__ae0e14748f90 {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) {x : ℂ} (h : x ∈ Qbar) :
    lamC lam x = lam ⟨x, h⟩ := by sorry

alias «GlobalTheory».«KerJ».«CharVal».«lamC_mem'» := P2M_GlobalTheory_KerJ_CharVal_lamC_mem__ae0e14748f90
