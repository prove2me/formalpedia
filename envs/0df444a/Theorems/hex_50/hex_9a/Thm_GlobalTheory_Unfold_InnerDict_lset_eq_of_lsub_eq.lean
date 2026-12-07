-- Prove2me | Theorems.hex_50.hex_9a.Thm_GlobalTheory_Unfold_InnerDict_lset_eq_of_lsub_eq
-- name    : GlobalTheory.Unfold.InnerDict.lset_eq_of_lsub_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:27:17.052641+00:00
-- url     : https://prove2.me/theorems/509a3f14-e1dc-5f3d-af5e-41b4b841827e
-- title:
--   Inner Dict: lset eq of lsub eq
-- statement:
--   The Inner Dict construction uses the lset eq of lsub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalInnerDatumEqIffLocalDataEq.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalInnerDatumEqIffLocalDataEq.lean#L18-L18

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_25.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonGenericDatumLatticeEqPerpQuotientImageTermStatement
import Definitions.hex_76.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEqStatement
import Definitions.hex_51.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerPreimageEqOfLocalInnerLatticeEqStatement
import Definitions.hex_e3.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIdentificationEqOfGlobalLatticesEqStatement
import Definitions.hex_97.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalGraphEqOfLocalIotaAgreeStatement
import Definitions.hex_79.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalInnerDatumEqIffLocalDataEq
import Theorems.hex_d9.hex_12.Thm_GlobalTheory_Unfold_InnerLoc_lset_eq_of_lsub_eq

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
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.InnerDict

theorem GlobalTheory.Unfold.InnerDict.lset_eq_of_lsub_eq : ∀ (D : D7) (Z : LocDat D) (p : PlF D) {T : D.host.E} (G : LFlag (VS D) D.R.rS T) (Fr : LocNG.FrameD (locH Z p) D.R.rS), Fr.f = (fun a => frFac Z.δ p a • baseChange₂ D p (frame G a)) → ∀ Λ₁ Λ₂ : LV D, Submodule.IsLattice D.host.E Λ₁ → Submodule.IsLattice D.host.E Λ₂ → Lsub Λ₁ G = Lsub Λ₂ G → (locH Z p).Lset (lattice₂ D Z.M p Λ₁) Fr.f = (locH Z p).Lset (lattice₂ D Z.M p Λ₂) Fr.f := by sorry
