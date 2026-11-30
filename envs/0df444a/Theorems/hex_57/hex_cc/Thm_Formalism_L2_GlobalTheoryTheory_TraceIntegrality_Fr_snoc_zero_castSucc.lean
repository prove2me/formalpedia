-- Prove2me | Theorems.hex_57.hex_cc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_snoc_zero_castSucc
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.snoc_zero_castSucc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:16:39.627651+00:00
-- url     : https://prove2.me/theorems/57ccd63d-a40e-5033-b548-93d3a5d53793
-- title:
--   Fr: snoc zero cast Succ
-- statement:
--   The Fr construction uses the snoc zero cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L103-L104

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.snoc_zero_castSucc (r : ℕ) (y : Fin r → E) (j : Fin r) : snoc0 r y j.castSucc = y j := by sorry
