-- Prove2me | Theorems.hex_a1.hex_36.Thm_GlobalTheory_DblCos_img_mul
-- name    : GlobalTheory.DblCos.img_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:26:50.768066+00:00
-- url     : https://prove2.me/theorems/a136fb92-4dd0-5edd-9ea2-6792a05fe8a3
-- title:
--   Dbl Cos: img mul
-- statement:
--   The Dbl Cos construction uses the img mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteDoubleCosetsRationalLocalLatticeStabilizer.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FiniteDoubleCosetsRationalLocalLatticeStabilizer.lean#L21-L31

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_a9.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemH0sub
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_94.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrincipleStatement
import Definitions.hex_23.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalLatticeClassesFiniteLocalOrbitsStatement
import Definitions.hex_c6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalAutomorphismLocalExtensionMovesLatticesStatement
import Definitions.hex_45.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteDoubleCosetsRationalLocalLatticeStabilizer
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
open GlobalTheory GlobalTheory.DblCos
variable {D : D7}

theorem GlobalTheory.DblCos.img_mul (p : PlF D) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
    (a b : Vp D p ≃ₗ[(D.s.atP p).Ep] Vp D p) (Λ : Submodule (M p).L.O (Vp D p)) :
    LocNG.img (a * b) Λ = LocNG.img a (LocNG.img b Λ) := by sorry
