-- Prove2me | Theorems.hex_c2.hex_73.Thm_Formalism_MainNotions_UnusedSlot80_LevR_trans_prim
-- name    : Formalism.MainNotions.UnusedSlot80.LevR.trans_prim
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:36:10.495606+00:00
-- url     : https://prove2.me/theorems/c273c4ed-ae43-521c-a7b3-47f649331454
-- title:
--   Lev R: trans prim
-- statement:
--   The Lev R construction uses the trans prim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L714-L848
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LocalizationQuotientSeparatedDvd.lean#L714-L848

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
set_option maxHeartbeats 800000

theorem Formalism.MainNotions.UnusedSlot80.LevR.trans_prim {l : ℕ} [Fact l.Prime] (P : LocPrime l) {K LL : FinExt l}
    (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) (Module.finrank ℚ_[l] ↥(K0 K)))
    (hcard : W.DelF.card = l - 1) (hζ₁ : IsPrimitiveRoot (P.ζQ 1) l)
    (ζ' : Om l) (hζ' : IsPrimitiveRoot ζ' l) :
    ∃ g : ↥(GK K), (g : GQ l) (P.ζQ 1) = ζ' := by sorry
