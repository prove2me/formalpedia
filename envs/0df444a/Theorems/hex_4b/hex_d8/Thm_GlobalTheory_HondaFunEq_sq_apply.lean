-- Prove2me | Theorems.hex_4b.hex_d8.Thm_GlobalTheory_HondaFunEq_sq_apply
-- name    : GlobalTheory.HondaFunEq.sq_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:24:31.808558+00:00
-- url     : https://prove2.me/theorems/4bd8e12f-e718-565d-8a37-7d47bf0dc931
-- title:
--   Honda Fun Eq: sq apply
-- statement:
--   The Honda Fun Eq construction uses the sq apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFunctionalEquationOneTermType.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaFunctionalEquationOneTermType.lean#L12-L13

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_2d.hex_e8.Def_Formalism_TorsionNormIteration_LubinTateExample
import Definitions.hex_66.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFunctionalEquationOneTermType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HondaFunEq
variable {K : Type} [NormedField K]

theorem GlobalTheory.HondaFunEq.sq_apply (σ : K →+* K) (a : K) : (σ ^ 2) a = σ (σ a) := by sorry
