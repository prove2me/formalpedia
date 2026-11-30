-- Prove2me | Theorems.hex_98.hex_95.Thm_Formalism_MainNotions_N_Ln34_univLinkPf_deep_sub
-- name    : Formalism.MainNotions.N.Ln34.univLinkPf_deep_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:17:26.863791+00:00
-- url     : https://prove2.me/theorems/98953fb5-aff4-5c6f-b533-1c41bdc16fec
-- title:
--   Ln34: univ Link Pf deep sub
-- statement:
--   The Ln34 construction uses the univ Link Pf deep sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPf.lean#L9-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/UnivLinkPf.lean#L9-L19

import Definitions.hex_d9.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPfB
import Definitions.hex_80.hex_47.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UnivLinkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules Formalism.MainNotions.N.Ln34.UnivLinkPf

theorem Formalism.MainNotions.N.Ln34.univLinkPf_deep_sub {up : Bool} {bτ S η h' : ℕ} (hb : η < bτ) (hS : bτ + S ≤ h') :
    deep up bτ S ∪ Set.Icc (-(η : ℤ)) η ⊆ Set.Icc (-(h' : ℤ)) h' := by sorry
