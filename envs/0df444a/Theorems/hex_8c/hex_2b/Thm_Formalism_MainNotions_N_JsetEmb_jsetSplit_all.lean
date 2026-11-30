-- Prove2me | Theorems.hex_8c.hex_2b.Thm_Formalism_MainNotions_N_JsetEmb_jsetSplit_all
-- name    : Formalism.MainNotions.N.JsetEmb.jsetSplit_all
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T18:09:09.480916+00:00
-- url     : https://prove2.me/theorems/8c2bf011-75c8-54d5-8f04-b578c3dc3dec
-- title:
--   Jset Emb: jset Split all
-- statement:
--   The Jset Emb construction uses the jset Split all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L413-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JsetEmb.lean#L413-L423

import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ee.hex_85.Def_Lemmata_GeneralBFactUpperForm_Imports
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
import Definitions.hex_5e.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JsetEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.JsetEmb
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Module

theorem Formalism.MainNotions.N.JsetEmb.jsetSplit_all : ∀ (D : D7) (HW : HWOf D.loc) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ) (LL : FinExt l)
    (h : Good K s LL) (Y : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (a : ℤ),
    a ∈ Formalism.MainNotions.LocalSituation.Jset (Formalism.MainNotions.LocalSituation.sit D.loc HW l (D.locA l) K s LL h) Y →
    ∃ τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1, IsJumpV ((D.loc l).PD K) Y.ρ τ a := by sorry
