-- Prove2me | Theorems.hex_ce.hex_8b.Thm_GlobalTheory_Unfold_Inter_unip_of
-- name    : GlobalTheory.Unfold.Inter.unip_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:56:40.541507+00:00
-- url     : https://prove2.me/theorems/ce8ba3bc-7c80-5b54-9284-b2a00520ee9b
-- title:
--   Inter: unip of
-- statement:
--   The Inter construction uses the unip of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueIsometryFixingBothFramesOfFrameAdapt.lean#L274-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUniqueIsometryFixingBothFramesOfFrameAdapt.lean#L274-L296

import Mathlib
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_38.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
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
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Inter
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem GlobalTheory.Unfold.Inter.unip_of {s h : S.V ≃ₗ[E] S.V} (hi : s ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hh : h ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    {F : FlagG S r T} (hs : Stab s F) (M W : Submodule E S.V) (hc : IsCompl M W) (hX : F.X ≤ M)
    (hM : ∀ m ∈ M, h m = m) (hW : ∀ w ∈ W, h w = s w) (hMW : ∀ w ∈ W, ∀ m ∈ M, S.hT m w = 0)
    (hh2 : ∀ m ∈ M, (∀ x ∈ F.X, S.hT x m = 0) → s m - m ∈ F.X) : Unip F (h⁻¹ * s) := by sorry
