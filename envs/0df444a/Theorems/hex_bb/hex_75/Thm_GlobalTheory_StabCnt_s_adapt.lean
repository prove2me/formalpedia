-- Prove2me | Theorems.hex_bb.hex_75.Thm_GlobalTheory_StabCnt_s_adapt
-- name    : GlobalTheory.StabCnt.s_adapt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:34:44.011835+00:00
-- url     : https://prove2.me/theorems/bb757a27-ebad-5120-8116-f290409bbc58
-- title:
--   Stab Cnt: s adapt
-- statement:
--   The Stab Cnt construction uses the s adapt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardStabilizerInnerDatumRowDoubleCoset.lean#L35-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardStabilizerInnerDatumRowDoubleCoset.lean#L35-L51

import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_fe.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameAdaptedIsometryOfFixingBothFrames
import Definitions.hex_83.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerDatumStableIffIdentificationsCompatibleStatement
import Definitions.hex_08.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerDatumStabiliserFromAdaptedPairStatement
import Definitions.hex_b6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdaptStatement
import Definitions.hex_c8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameInnerDifferByRationalUnipotentStatement
import Definitions.hex_24.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardStabilizerInnerDatumRowDoubleCoset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.StabCnt
open Formalism.L2.SG.Pf
variable {D : D7} {T T' : D.host.E}
variable {F0 F : LFlag (VS D) D.R.rS T} {F0' F' : LFlag (VS D) D.R.rS T'} {γ g : GV D}

theorem GlobalTheory.StabCnt.s_adapt (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT) (hg : Adapt g F0 F) (hg' : Adapt g (mapLF γ F0') F')
    {b₁ b₂ n n' : GV D} (hb1 : Adapt b₁ F0 F0) (hb2 : Adapt b₂ F0' F0') (hn : n ∈ NRat F0) (hn' : n' ∈ NRat F0')
    (he : b₁ * γ * b₂⁻¹ = n * γ * n') :
    Adapt (g * n⁻¹ * b₁ * g⁻¹) F F ∧ Adapt (g * n⁻¹ * b₁ * g⁻¹) F' F' ∧
      g * n⁻¹ * b₁ * g⁻¹ = (g * γ) * (n' * b₂) * (g * γ)⁻¹ := by sorry
