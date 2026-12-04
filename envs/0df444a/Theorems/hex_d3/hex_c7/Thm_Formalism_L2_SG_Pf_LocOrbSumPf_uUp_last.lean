-- Prove2me | Theorems.hex_d3.hex_c7.Thm_Formalism_L2_SG_Pf_LocOrbSumPf_uUp_last
-- name    : Formalism.L2.SG.Pf.LocOrbSumPf.uUp_last
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:18:25.480583+00:00
-- url     : https://prove2.me/theorems/d3c7f41a-8cc6-5fdc-82a3-6b3100489613
-- title:
--   Loc Orb Sum Pf: u Up last
-- statement:
--   The Loc Orb Sum Pf construction uses the u Up last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/LocOrbSumGlue.lean#L102-L106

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

theorem Formalism.L2.SG.Pf.LocOrbSumPf.uUp_last {R : Type} [CommRing R] {n : ℕ} (w : Loc.Pt R (n + 1)) (y : Loc.IN w → R) (j : Fin (n + 1)) :
    Loc.uUp w y (Fin.last n) j = if j = Fin.last n then 1 else 0 := by sorry
