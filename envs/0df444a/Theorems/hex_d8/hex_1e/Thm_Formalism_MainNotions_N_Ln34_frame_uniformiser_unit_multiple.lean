-- Prove2me | Theorems.hex_d8.hex_1e.Thm_Formalism_MainNotions_N_Ln34_frame_uniformiser_unit_multiple
-- name    : Formalism.MainNotions.N.Ln34.frame_uniformiser_unit_multiple
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:08:36.190139+00:00
-- url     : https://prove2.me/theorems/d81eabdb-8769-50cd-b52d-cd3e4c7b73d5
-- title:
--   Ln34: frame uniformiser unit multiple
-- statement:
--   The Ln34 construction uses the frame uniformiser unit multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfHyp.lean#L67-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/FramePfHyp.lean#L67-L81

import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_e1.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfHyp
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
set_option maxHeartbeats 1000000

theorem Formalism.MainNotions.N.Ln34.frame_uniformiser_unit_multiple (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h1 : adm1 D HW F Cm) (l : ℕ) [hpf : Fact l.Prime] (hl : l ≠ 2)
    (K LL : FinExt l) (hG : Good K 1 LL) (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL))
    (hT : IsCrys ((D.loc l).PD K) T.ρ) :
    ∃ (π'₀ : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K))) (w₀ : (LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K)))ˣ),
      π'₀ = (w₀ : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K))) * letπ ^ sK l K ∧
        Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters ((HW l).W K 1 LL hG) T π'₀ := by sorry
