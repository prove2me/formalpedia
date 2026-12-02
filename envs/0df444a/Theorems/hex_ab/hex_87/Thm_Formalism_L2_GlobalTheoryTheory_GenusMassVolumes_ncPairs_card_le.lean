-- Prove2me | Theorems.hex_ab.hex_87.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_ncPairs_card_le
-- name    : Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ncPairs_card_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T17:20:34.204313+00:00
-- url     : https://prove2.me/theorems/ab87e328-a861-5bd2-ae5e-24363971f215
-- title:
--   Genus Mass Volumes: nc Pairs card le
-- statement:
--   The Genus Mass Volumes construction uses the nc Pairs card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/TheoremThreeAllUnitary.lean#L10-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL5/TheoremThreeAllUnitary.lean#L10-L40

import Definitions.hex_aa.hex_68.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_VolumeAndDsigCompatOfCompatibleData
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_cf.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_TheoremThreeAllUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset

theorem Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.ncPairs_card_le {N : ℕ} (s : Fin N → Bool) :
    (∑ a : Fin N, (univ.filter (fun b : Fin N => a < b ∧ s a ≠ s b)).card) ≤ nPlus s * nMinus s := by sorry
