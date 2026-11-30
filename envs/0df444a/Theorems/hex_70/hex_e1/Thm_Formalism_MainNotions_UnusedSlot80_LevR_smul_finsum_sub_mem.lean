-- Prove2me | Theorems.hex_70.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_LevR_smul_finsum_sub_mem
-- name    : Formalism.MainNotions.UnusedSlot80.LevR.smul_finsum_sub_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:36:00.840546+00:00
-- url     : https://prove2.me/theorems/70e1e316-44b8-527e-8d18-fc15d034beab
-- title:
--   Lev R: smul finsum sub mem
-- statement:
--   The Lev R construction uses the smul finsum sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L31-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L31-L42

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {R M : Type} [Field R] [AddCommGroup M] [Module R M]

theorem Formalism.MainNotions.UnusedSlot80.LevR.smul_finsum_sub_mem (S : Submodule R M) (c : R) {g : ℕ → M} (hfin : (Function.support g).Finite)
    (w : M) (h0 : c • g 0 - w ∈ S) (hg : ∀ i, 1 ≤ i → c • g i ∈ S) : c • (∑ᶠ i, g i) - w ∈ S := by sorry
