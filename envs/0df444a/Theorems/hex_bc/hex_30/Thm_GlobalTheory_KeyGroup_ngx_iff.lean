-- Prove2me | Theorems.hex_bc.hex_30.Thm_GlobalTheory_KeyGroup_ngx_iff
-- name    : GlobalTheory.KeyGroup.ngx_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:34:01.39349+00:00
-- url     : https://prove2.me/theorems/bc306f19-4f3b-5b99-ae5c-907c472a154d
-- title:
--   Key Group: ngx iff
-- statement:
--   The Key Group construction uses the ngx iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSubgroupUnitriangularPairsKeepingDoubleCos.lean#L50-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSubgroupUnitriangularPairsKeepingDoubleCos.lean#L50-L61

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Definitions.hex_52.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SymmMemOfMem
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubgroupUnitriangularPairsKeepingDoubleCos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KeyGroup
variable {D : D7}

theorem GlobalTheory.KeyGroup.ngx_iff {T T1 : D.host.E} {F : LFlag (VS D) D.R.rS T} {F1 : LFlag (VS D) D.R.rS T1}
    {G1 : LFlag (VS D) D.R.rS T1} {β : GV D} {Λ : LV D} (g : ℕ) (hΛ : ∀ x, β x ∈ Λ ↔ x ∈ Λ)
    (hF : ∀ x, β x ∈ Xsp F ↔ x ∈ Xsp F) (hX : ∀ x, β x ∈ Xsp G1 ↔ x ∈ Xsp F1) (x : (VS D).V) :
    β x ∈ NgX Λ g F G1 ↔ x ∈ NgX Λ g F F1 := by sorry
