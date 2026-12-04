-- Prove2me | Theorems.hex_76.hex_6c.Thm_GlobalTheory_IsotropicLift_z_mem_LamStd
-- name    : GlobalTheory.IsotropicLift.z_mem_LamStd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:49:18.968597+00:00
-- url     : https://prove2.me/theorems/766c57c5-962a-5aa4-90ce-551c5ecf2e03
-- title:
--   Isotropic Lift: z mem Lam Std
-- statement:
--   The Isotropic Lift construction uses the z mem Lam Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAddIsotropicSpanMemLocallyStandardLattice.lean#L95-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAddIsotropicSpanMemLocallyStandardLattice.lean#L95-L105

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_73.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GluedUnimodularLatticeIffLocalCompletions
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAddIsotropicSpanMemLocallyStandardLattice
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
open GlobalTheory GlobalTheory.IsotropicLift
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem GlobalTheory.IsotropicLift.z_mem_LamStd (H : HermSp M V) {r : ℕ} (Fr : FrameD H r) {L : Submodule M.L.O (H.Wb Fr.f)}
    (hL : Fr.IsInner L) : Fr.z ∈ Fr.LamStd L := by sorry
