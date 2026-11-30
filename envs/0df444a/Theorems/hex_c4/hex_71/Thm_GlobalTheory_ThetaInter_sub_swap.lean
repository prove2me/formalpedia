-- Prove2me | Theorems.hex_c4.hex_71.Thm_GlobalTheory_ThetaInter_sub_swap
-- name    : GlobalTheory.ThetaInter.sub_swap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T21:06:20.551343+00:00
-- url     : https://prove2.me/theorems/c471565c-37fe-49dd-8df6-1f1881c483b5
-- title:
--   Theta Inter: sub swap
-- statement:
--   The Theta Inter construction uses the sub swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralDensEqZero.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralDensEqZero.lean#L27-L30

import Mathlib
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_IsSemiChar
import Definitions.hex_6b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IntegrableOnFundamentalDomainOfContinuous
import Definitions.hex_7a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralDensEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaInter
open Formalism.L2.Th1.H Complex
open scoped BigOperators ComplexConjugate
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {H : Sesq V}

theorem GlobalTheory.ThetaInter.sub_swap (hH : IsHerm H) (x y : V) : H y x = H x y - 2 * I * (altE H x y : ℂ) := by sorry
