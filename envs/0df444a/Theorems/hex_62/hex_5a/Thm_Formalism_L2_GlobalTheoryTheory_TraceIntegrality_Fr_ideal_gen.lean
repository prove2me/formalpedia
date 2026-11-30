-- Prove2me | Theorems.hex_62.hex_5a.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_ideal_gen
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.ideal_gen
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:16:47.756412+00:00
-- url     : https://prove2.me/theorems/625a1b89-c7a2-5b59-8b7a-f05e28c85b97
-- title:
--   Fr: ideal gen
-- statement:
--   The Fr construction uses the ideal gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L17-L38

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.ideal_gen (M : ℕ) (hM : M ≠ 0) (J : Ideal (𝓞 E)) :
    ∃ a ∈ J, ∀ j ∈ J, ∃ c : 𝓞 E, ∃ j' ∈ J, j = c * a + (M : 𝓞 E) * j' := by sorry
