-- Prove2me | Theorems.hex_66.hex_66.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PartialLFunctionCharacter_eq_of_eqOn_re
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter.eq_of_eqOn_re
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:11:21.311444+00:00
-- url     : https://prove2.me/theorems/666673ba-fbca-5825-ba86-4707f3790b51
-- title:
--   Partial LFunction Character: eq of eq On re
-- statement:
--   The Partial LFunction Character construction uses the eq of eq On re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PartialLFunctionCharacter.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/PartialLFunctionCharacter.lean#L40-L45

import Mathlib
import Definitions.hex_c0.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NotRootUnity
import Definitions.hex_e2.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PartialLFunctionCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Mult IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.PartialLFunctionCharacter.eq_of_eqOn_re {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by sorry
