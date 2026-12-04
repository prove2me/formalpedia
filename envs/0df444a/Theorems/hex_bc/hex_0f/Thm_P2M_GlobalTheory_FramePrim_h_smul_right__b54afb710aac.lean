-- Prove2me | Theorems.hex_bc.hex_0f.Thm_P2M_GlobalTheory_FramePrim_h_smul_right__b54afb710aac
-- name    : P2M_GlobalTheory_FramePrim_h_smul_right__b54afb710aac
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:02:47.080007+00:00
-- url     : https://prove2.me/theorems/bc0f33fa-2b17-5cc8-bc05-89712f19fa8e
-- title:
--   P2 M Global Theory Frame Prim h smul right  b54afb710aac: P2 M Global Theory Frame Prim h smul right  b54afb710aac
-- statement:
--   The P2 M Global Theory Frame Prim h smul right  b54afb710aac construction uses the P2 M Global Theory Frame Prim h smul right  b54afb710aac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicFrameVectorPrimitiveInInnerLattice.lean#L121-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AnisotropicFrameVectorPrimitiveInInnerLattice.lean#L121-L122

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometry
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_bc.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfLocGlob
import Definitions.hex_bf.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicFrameVectorPrimitiveInInnerLattice
import Theorems.hex_5a.hex_d0.Thm_P2M_Formalism_L2_SG_CntLocal_h_smul_right__93c7534efb6d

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
open GlobalTheory GlobalTheory.FramePrim
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E]
  [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] {M : Model F E} {V : Type} [AddCommGroup V]
  [Module E V] (H : HermSp M V)

theorem P2M_GlobalTheory_FramePrim_h_smul_right__b54afb710aac (c : E) (x y : V) : H.h x (c • y) = M.L.cj c * H.h x y := by sorry

alias «GlobalTheory».«FramePrim».«h_smul_right'» := P2M_GlobalTheory_FramePrim_h_smul_right__b54afb710aac
