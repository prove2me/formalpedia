-- Prove2me | Theorems.hex_5d.hex_60.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_map_smulS
-- name    : Formalism.MainNotions.N.Ln34.CrystallineExponents.map_smulS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:57:32.80834+00:00
-- url     : https://prove2.me/theorems/5d60cbcd-b5f6-53da-8ff3-9f1dd8b1c346
-- title:
--   Crystalline Exponents: map smul S
-- statement:
--   The Crystalline Exponents construction uses the map smul S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsInfFilVEqBot.lean#L258-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsInfFilVEqBot.lean#L258-L265

import Mathlib
import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_34.hex_7f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExistsInfFilVEqBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CrystallineExponents
open Module
variable {LL : Type} [Field LL] {E : Type} [AddCommGroup E] [Module LL E]

theorem Formalism.MainNotions.N.Ln34.CrystallineExponents.map_smulS {E' : Type} [AddCommGroup E'] [Module LL E'] (π : E →ₗ[LL] E') {M : ℤ}
    {f : ℤ → E} (hf : LB M f) (g : PowerSeries LL) (j : ℤ) :
    π (smulS g f j) = smulS g (fun k => π (f k)) j := by sorry
