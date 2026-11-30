-- Prove2me | Theorems.hex_c2.hex_37.Thm_Formalism_MainNotions_N_Ln34_RankBounds_lcq_finite
-- name    : Formalism.MainNotions.N.Ln34.RankBounds.lcq_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:08:14.881605+00:00
-- url     : https://prove2.me/theorems/c23788cd-96a9-58de-ba1f-6e85713545e1
-- title:
--   Rank Bounds: lcq finite
-- statement:
--   The Rank Bounds construction uses the lcq finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankBounds.lean#L421-L444
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/RankBounds.lean#L421-L444

import Definitions.hex_f3.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_SecondPropositionRingAll
import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_c5.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankInverseBounds
import Definitions.hex_ea.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankLinkProof
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_41.hex_b3.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_RankBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.RankBounds
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
open scoped Classical
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

theorem Formalism.MainNotions.N.Ln34.RankBounds.lcq_finite (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (h1 : adm1 D HW F Cm) (l : ℕ) [Fact l.Prime] (hl : l ≠ 2)
    (K LL : FinExt l) (hG : Good K 1 LL) (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K)))
    (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL))
    (hR : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E)
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (hT : IsCrys ((D.loc l).PD K) T.ρ)
    (c : ZMod (finrank ℚ_[l] ↥(K0 K))) :
    Module.Finite ↥(OL LL) (LcQ ((HW l).W K 1 LL hG) T π' c) := by sorry
