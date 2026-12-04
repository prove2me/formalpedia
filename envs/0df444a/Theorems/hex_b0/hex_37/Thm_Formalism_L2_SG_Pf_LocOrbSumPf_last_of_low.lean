-- Prove2me | Theorems.hex_b0.hex_37.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_last_of_low
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.last_of_low
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:14:24.403787+00:00
-- url     : https://prove2.me/theorems/b037e8c7-8e43-5224-8073-446e50af9fbd
-- title:
--   Loc Orb Sum Pf: last of low
-- statement:
--   The Loc Orb Sum Pf construction uses the last of low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L82-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L82-L87

import Definitions.hex_a5.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumPf
import Definitions.hex_8d.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbSumGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.LocOrbSumPf
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut MeasureTheory
open Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.LocOrbSumPf.last_of_low {R : Type} [CommRing R] {n : ℕ} (l : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h1 : ∀ a, l a a = 1) (h2 : ∀ a b, a < b → l a b = 0) (i : Fin (n + 1)) :
    l i (Fin.last n) = if i = Fin.last n then 1 else 0 := by sorry
