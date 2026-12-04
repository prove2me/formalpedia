-- Prove2me | Theorems.hex_94.hex_15.Thm_Formalism_L2_PairingIndexBounds_Eq_J_thZeroSpans
-- name    : Formalism.L2.PairingIndexBounds.Eq.J.thZeroSpans
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T18:25:31.674656+00:00
-- url     : https://prove2.me/theorems/941566cd-64c5-5868-a935-cc70f06d3717
-- title:
--   J: th Zero Spans
-- statement:
--   The J construction uses the th Zero Spans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/OneEntryMem.lean#L151-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/IntegralSquareRoots/OneEntryMem.lean#L151-L163

import Definitions.hex_8e.hex_48.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_ZeroInjectionMemFourthPower
import Definitions.hex_8e.hex_b2.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_OneEntryMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.MainNotions Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Eq Formalism.L2.Ker
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {B : Ker.Base D cc δ}

theorem Formalism.L2.PairingIndexBounds.Eq.J.thZeroSpans (hS : B.StdOK) (N N' : ℕ) : B.ThZeroSpans N N' := by sorry
