-- Prove2me | Theorems.hex_79.hex_ea.Thm_GlobalTheory_Unfold_InnerDict_gdat_eq_iff
-- name    : GlobalTheory.Unfold.InnerDict.gdat_eq_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:47:48.40713+00:00
-- url     : https://prove2.me/theorems/79eadaaa-6963-51b9-abd2-cbd63fef7799
-- title:
--   Inner Dict: gdat eq iff
-- statement:
--   The Inner Dict construction uses the gdat eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalInnerDatumEqIffLocalDataEq.lean#L29-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalInnerDatumEqIffLocalDataEq.lean#L29-L72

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

theorem GlobalTheory.Unfold.InnerDict.gdat_eq_iff : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ (F : LFlag (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)) (F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)) (w : Point D.host.E (D.R.rS + 1)), ZhatOM (ZhatL F F') = ptMat w → Gval F F' ≠ 0 → ∀ (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS), Based Z FP (Tu D u) (Tu D u') F F' → (∀ p, (FP p).RelG (LocNG.theta (Z.M p))) → ∀ (Λ₁ Λ₂ : LV D) (y₁ y₂ : Dat Z FP), LocOver Λ₁ y₁ → LocOver Λ₂ y₂ → (gdat F F' Λ₁ = gdat F F' Λ₂ ↔ y₁ = y₂) := by sorry
