-- Prove2me | Theorems.hex_69.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_Br_hform_add_right
-- name    : Formalism.L2.GlobalTheoryTheory.Br.hform_add_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:22:26.661888+00:00
-- url     : https://prove2.me/theorems/69193607-02a8-4ad1-bec1-5c4d262be5b6
-- title:
--   Br: hform add right
-- statement:
--   The Br construction uses the hform add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/LengthInverseBound.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/LengthInverseBound.lean#L18-L19

import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Mathlib
import Definitions.hex_66.hex_41.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_InvariantKernelTraceVanishes
import Definitions.hex_ce.hex_96.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_LengthInverseBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open NumberField Formalism.UG
variable {E : Type} [Field E] {n : ℕ} (σ : E →+* E) (J : Matrix (Fin n) (Fin n) E)

theorem Formalism.L2.GlobalTheoryTheory.Br.hform_add_right (x y y' : Fin n → E) : hform σ J x (y + y') = hform σ J x y + hform σ J x y' := by sorry
