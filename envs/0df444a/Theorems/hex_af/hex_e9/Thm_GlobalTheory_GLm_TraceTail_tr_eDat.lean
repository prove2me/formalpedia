-- Prove2me | Theorems.hex_af.hex_e9.Thm_GlobalTheory_GLm_TraceTail_tr_eDat
-- name    : GlobalTheory.GLm.TraceTail.tr_eDat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T18:56:14.132511+00:00
-- url     : https://prove2.me/theorems/afe9e8dc-d586-504a-bd23-efe47e3b4ba1
-- title:
--   Trace Tail: tr e Dat
-- statement:
--   The Trace Tail construction uses the tr e Dat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L21-L29

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.TraceTail
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.TraceTail.tr_eDat (N : ℕ) (P : Mt g N → Prop) (φ : Mt g N → ZMod g) (ψ : AddChar (ZMod g) ℂ)
    (χ : Gn g N → ℂ) :
    tr (eDat g N P φ ψ) χ = ((Finset.univ.filter fun u : Gn g N => P (u : Mt g N)).card : ℂ)⁻¹ *
      ∑ u : Gn g N, if P (u : Mt g N) then (ψ (φ (u : Mt g N)))⁻¹ * χ u else 0 := by sorry
