-- Prove2me | Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
-- name    : Formalism.L2.NG.IsoRep.trans
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:55:56.577437+00:00
-- url     : https://prove2.me/theorems/a15059c6-1e2e-5057-8d55-e96596e1929e
-- title:
--   Iso Rep: trans
-- statement:
--   The Iso Rep construction uses the trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/Checks.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GaloisLevelStructure/Checks.lean#L50-L54

import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_5b.hex_86.Def_Formalism_LocalToGlobal_GaloisLevelStructure_Checks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions ReciprocityTheory.Aut Formalism.AUTREP
open Formalism Formalism.L2
open Formalism.L2.NG
open NumberField ReciprocityTheory.Aut Formalism.AUTREP
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
  {W W' W'' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] [AddCommGroup W''] [Module ℂ W'']

theorem Formalism.L2.NG.IsoRep.trans {S : Submodule ℂ (GAf L n → W)} {S' : Submodule ℂ (GAf L n → W')}
    {S'' : Submodule ℂ (GAf L n → W'')} (h1 : IsoRep S S') (h2 : IsoRep S' S'') : IsoRep S S'' := by sorry
