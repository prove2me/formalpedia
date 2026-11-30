-- Prove2me | Theorems.hex_49.hex_a1.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_Ub_anti
-- name    : Formalism.MainNotions.N.Ln34.CrystallineExponents.Ub_anti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:57:35.404829+00:00
-- url     : https://prove2.me/theorems/49a14c79-f596-4f7a-a18b-8c522f2831a8
-- title:
--   Crystalline Exponents: Ub anti
-- statement:
--   The Crystalline Exponents construction uses the Ub anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsInfFilVEqBot.lean#L113-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/ExistsInfFilVEqBot.lean#L113-L117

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

theorem Formalism.MainNotions.N.Ln34.CrystallineExponents.Ub_anti {r : ℕ} (Fil : ℤ → Submodule LL E) (e : Fin r → ℤ → E) {j j' : ℤ} (h : j ≤ j') :
    Ub Fil e j' ≤ Ub Fil e j := by sorry
