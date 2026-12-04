-- Prove2me | Theorems.hex_af.hex_f3.Thm_GlobalTheory_FlagChange_e_mem_X
-- name    : GlobalTheory.FlagChange.e_mem_X
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:57:07.210594+00:00
-- url     : https://prove2.me/theorems/aff323f0-a2a0-5bed-8626-4ed02d9babb4
-- title:
--   Flag Change: e mem X
-- statement:
--   The Flag Change construction uses the e mem X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularChangeRationalFlagIffRationalUnipot.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularChangeRationalFlagIffRationalUnipot.lean#L37-L38

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_cd.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupMUIndep
import Definitions.hex_50.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipot
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_93.hex_a3.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_e_mem_X
import Theorems.hex_49.hex_1f.Thm_PI_FRS_e_mem_X
import Theorems.hex_1c.hex_40.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_e_mem_X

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

theorem GlobalTheory.FlagChange.e_mem_X (F : FlagG S r T) (a : Fin r) : F.e a ∈ F.X := by sorry
