-- Prove2me | Theorems.hex_8a.hex_aa.Thm_Formalism_MainNotions_S_Loc_HermSp_LprU_Xp_le_span
-- name    : Formalism.MainNotions.S.Loc.HermSp.LprU.Xp_le_span
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:12:19.013036+00:00
-- url     : https://prove2.me/theorems/8aaad198-b0a4-508f-a8ba-1032ef2982e0
-- title:
--   Lpr U: Xp le span
-- statement:
--   The Lpr U construction uses the Xp le span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLprPfB.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarLprPfB.lean#L60-L68

import Mathlib
import Definitions.hex_cf.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfA
import Definitions.hex_58.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLprPfB
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.Loc.HermSp Formalism.MainNotions.S.Loc.HermSp.LprU
open Formalism.MainNotions.S.Loc.HermSp.CohU
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V}

theorem Formalism.MainNotions.S.Loc.HermSp.LprU.Xp_le_span {r : ℕ} (f f' : Fin (r + 1) → V) :
    H.Xp f ⊔ H.Xp f' ≤ Submodule.span E (Set.range (Sum.elim f f')) := by sorry
