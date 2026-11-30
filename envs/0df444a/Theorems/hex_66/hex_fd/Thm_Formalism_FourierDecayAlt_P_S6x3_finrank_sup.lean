-- Prove2me | Theorems.hex_66.hex_fd.Thm_Formalism_FourierDecayAlt_P_S6x3_finrank_sup
-- name    : Formalism.FourierDecayAlt.P.S6x3.finrank_sup
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T21:20:20.565052+00:00
-- url     : https://prove2.me/theorems/66fdb9af-c016-41ee-9d60-949db9dc1bcc
-- title:
--   S6x3: finrank sup
-- statement:
--   The S6x3 construction uses the finrank sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FinrankLeOfMapLe.lean#L219-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/FinrankLeOfMapLe.lean#L219-L228

import Definitions.hex_c7.hex_e4.Def_Formalism_HermitianCurvature_PrimeToDifferent
import Definitions.hex_dd.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FinrankLeOfMapLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S6x3
open Formalism.FourierDecayAlt.S6
open NumberField NumberField.IsCMField Module
open scoped nonZeroDivisors
variable (E : Type) [Field E] [NumberField E] [IsCMField E]

theorem Formalism.FourierDecayAlt.P.S6x3.finrank_sup (N₁ N₂ : Submodule ℤ E) [Module.Finite ℤ N₁] [Module.Finite ℤ N₂]
    (h : Disjoint N₁ N₂) : finrank ℤ ↥(N₁ ⊔ N₂) = finrank ℤ N₁ + finrank ℤ N₂ := by sorry
