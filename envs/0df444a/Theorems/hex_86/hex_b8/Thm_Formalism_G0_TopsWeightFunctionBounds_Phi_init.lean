-- Prove2me | Theorems.hex_86.hex_b8.Thm_Formalism_G0_TopsWeightFunctionBounds_Phi_init
-- name    : Formalism.G0.TopsWeightFunctionBounds.Phi_init
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:41:28.53132+00:00
-- url     : https://prove2.me/theorems/86b8cc06-2a5f-4159-9b5b-734fbd2460fe
-- title:
--   Tops Weight Function Bounds: Phi init
-- statement:
--   The Tops Weight Function Bounds construction uses the Phi init property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/TopsChoicePartB.lean#L245-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SubspaceCounting/SubspaceCountingProofs/TopsChoicePartB.lean#L245-L257

import Definitions.hex_b2.hex_c6.Def_Formalism_SubspaceCounting_TopsChoiceSecondBound
import Definitions.hex_3a.hex_f6.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TopsChoicePartB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
noncomputable section
open scoped BigOperators
open Formalism Formalism.G0 Formalism.G0.TopsWeightFunctionBounds
variable {R L₂ : ℕ} {δ : ℝ}

theorem Formalism.G0.TopsWeightFunctionBounds.Phi_init (h0 : 0 ≤ δ) (hL : 1 ≤ L₂) (hLδ : (L₂ : ℝ) * δ ≤ 1) (hR : 1 ≤ R)
    {K : ℕ} (hK : 1 ≤ K) (ev : Bool) :
    Phi R L₂ δ (.run K 0 0 true ev) ≤ (1 - aF L₂ δ ^ R) ^ K := by sorry
