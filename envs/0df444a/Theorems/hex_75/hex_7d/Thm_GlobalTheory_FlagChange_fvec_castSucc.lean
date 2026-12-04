-- Prove2me | Theorems.hex_75.hex_7d.Thm_GlobalTheory_FlagChange_fvec_castSucc
-- name    : GlobalTheory.FlagChange.fvec_castSucc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:49:49.831185+00:00
-- url     : https://prove2.me/theorems/757d273d-6fb6-5a0e-b1cb-7452247c6488
-- title:
--   Flag Change: fvec cast Succ
-- statement:
--   The Flag Change construction uses the fvec cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularChangeRationalFlagIffRationalUnipot.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularChangeRationalFlagIffRationalUnipot.lean#L28-L29

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_cd.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupMUIndep
import Definitions.hex_50.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipot
import Theorems.hex_60.hex_dc.Thm_PI_FRS_fvec_castSucc
import Theorems.hex_81.hex_88.Thm_PI_ScalarPairDr_W_fvec_castSucc
import Theorems.hex_23.hex_86.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_castSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlagChange
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem GlobalTheory.FlagChange.fvec_castSucc (F : FlagG S r T) (a : Fin r) : F.fvec a.castSucc = F.e a := by sorry
