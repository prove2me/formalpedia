-- Prove2me | Theorems.hex_9f.hex_ee.Thm_GlobalTheory_KeyGroup_iota_transport
-- name    : GlobalTheory.KeyGroup.iota_transport
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:29:58.957485+00:00
-- url     : https://prove2.me/theorems/9fee277c-1ca3-5231-945c-aaffd10a9760
-- title:
--   Key Group: iota transport
-- statement:
--   The Key Group construction uses the iota transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSubgroupUnitriangularPairsKeepingDoubleCos.lean#L158-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSubgroupUnitriangularPairsKeepingDoubleCos.lean#L158-L169

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_41.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UnitriangularLatticeStabiliserSubFrameAutomorphi
import Definitions.hex_52.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SymmMemOfMem
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_e0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubgroupUnitriangularPairsKeepingDoubleCos
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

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
variable {D : D7} {T T' : D.host.E} (F : LFlag (VS D) D.R.rS T) (F0' : FlagG (VS D) D.R.rS T') (Λ : LV D)
variable {F F0' Λ}

theorem GlobalTheory.KeyGroup.iota_transport {F1 F2 G1 G2 : LFlag (VS D) D.R.rS T'} (g : ℕ) {a β : GV D}
    (hi : a ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hΛ : ∀ x, a x ∈ Λ ↔ x ∈ Λ) (hF : ∀ x, a x ∈ Xsp F ↔ x ∈ Xsp F)
    (h1 : ∀ x, a x ∈ Xsp G1 ↔ x ∈ Xsp F1) (h2 : ∀ x, a x ∈ Xsp G2 ↔ x ∈ Xsp F2)
    (h : IotaCompat Λ F F1 F2 β g) : IotaCompat Λ F G1 G2 (a * β * a⁻¹) g := by sorry
