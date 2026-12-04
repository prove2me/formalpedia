-- Prove2me | Theorems.hex_9d.hex_ae.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_FsLA_zhatOM_eq_mul
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.zhatOM_eq_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:31:02.295941+00:00
-- url     : https://prove2.me/theorems/9dae7028-c00a-5087-9636-21d161ccaf9c
-- title:
--   Fs LA: zhat OM eq mul
-- statement:
--   The Fs LA construction uses the zhat OM eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarMinors.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarMinors.lean#L41-L46

import Mathlib
import Definitions.hex_2d.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarFrame
import Definitions.hex_ee.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarMinors
import Theorems.hex_5f.hex_0b.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_zhatOM_eq_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.FsLA.zhatOM_eq_mul {r : ℕ} (X : Matrix (Fin (r + 1)) (Fin (r + 1)) E) : ZhatOM X = X * ZhatOM 1 := by sorry
