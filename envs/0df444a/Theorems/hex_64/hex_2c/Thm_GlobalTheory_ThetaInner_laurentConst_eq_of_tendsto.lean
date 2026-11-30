-- Prove2me | Theorems.hex_64.hex_2c.Thm_GlobalTheory_ThetaInner_laurentConst_eq_of_tendsto
-- name    : GlobalTheory.ThetaInner.laurentConst_eq_of_tendsto
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:31:55.203639+00:00
-- url     : https://prove2.me/theorems/642c2bf7-8d5a-5b21-af8e-1fd1ad9c2c67
-- title:
--   Theta Inner: laurent Const eq of tendsto
-- statement:
--   The Theta Inner construction uses the laurent Const eq of tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentConstEqOfTendsto.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LaurentConstEqOfTendsto.lean#L8-L30

import Mathlib
import Definitions.hex_31.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilAnisotropic
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.ThetaInner
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThetaInner

theorem GlobalTheory.ThetaInner.laurentConst_eq_of_tendsto :
    ∀ (h : ℂ → ℂ) (s₀ c c' : ℂ), LaurentConst h s₀ c → Tendsto h (𝓝[≠] s₀) (𝓝 c') → c = c' := by sorry
