-- Prove2me | Theorems.hex_54.hex_08.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_genMod
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.genMod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:16:37.638887+00:00
-- url     : https://prove2.me/theorems/54085ac7-c628-5eae-a989-4d0d48a549ec
-- title:
--   Fr: gen Mod
-- statement:
--   The Fr construction uses the gen Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L183-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/PFrGen.lean#L183-L185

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

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr.genMod (M : ℕ) (hM : M ≠ 0) {r : ℕ} (Λ : Submodule (𝓞 E) (Fin r → E)) (hΛ : Module.Finite (𝓞 E) Λ) :
    GenMod Λ M := by sorry
