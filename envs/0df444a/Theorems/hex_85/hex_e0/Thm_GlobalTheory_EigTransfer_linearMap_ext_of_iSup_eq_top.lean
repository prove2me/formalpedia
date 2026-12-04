-- Prove2me | Theorems.hex_85.hex_e0.Thm_GlobalTheory_EigTransfer_linearMap_ext_of_iSup_eq_top
-- name    : GlobalTheory.EigTransfer.linearMap_ext_of_iSup_eq_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:52:10.861596+00:00
-- url     : https://prove2.me/theorems/85e03b42-0343-5b50-b9c8-9031936d8bf3
-- title:
--   Eig Transfer: linear Map ext of i Sup eq top
-- statement:
--   The Eig Transfer construction uses the linear Map ext of i Sup eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinearMapExtOfISupEqTop.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LinearMapExtOfISupEqTop.lean#L8-L15

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_89.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LinearMapExtOfISupEqTop
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory GlobalTheory.EigTransfer

theorem GlobalTheory.EigTransfer.linearMap_ext_of_iSup_eq_top {E F C : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (Ec : C → Submodule ℂ E) (htop : (⨆ c, Ec c) = ⊤) (f g : E →ₗ[ℂ] F)
    (h : ∀ c, ∀ w ∈ Ec c, f w = g w) : f = g := by sorry
