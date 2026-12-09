-- Prove2me | Theorems.hex_ad.hex_9c.Thm_P2M_GlobalTheory_ResidueEisenstein_LeviConj_cT_smul__d8511151e6fc
-- name    : P2M_GlobalTheory_ResidueEisenstein_LeviConj_cT_smul__d8511151e6fc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:43:03.450023+00:00
-- url     : https://prove2.me/theorems/ad9c88de-6a7c-5b3b-aff4-bee4378f3e51
-- title:
--   P2 M Global Theory Residue Eisenstein Levi Conj c T smul  d8511151e6fc: P2 M Global Theory Residue Eisenstein Levi Conj c T smul  d8511151e6fc
-- statement:
--   The P2 M Global Theory Residue Eisenstein Levi Conj c T smul  d8511151e6fc construction uses the P2 M Global Theory Residue Eisenstein Levi Conj c T smul  d8511151e6fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviConjScalarIdeleUnipotentCoordinates.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviConjScalarIdeleUnipotentCoordinates.lean#L28-L30

import Mathlib
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_56.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLv
import Definitions.hex_43.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrOfIsotropic
import Definitions.hex_1f.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinatesGroupLaw
import Definitions.hex_40.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFrameCoordsOfMemIsotropicUnipoten
import Definitions.hex_c9.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentRadicalPointWithCoords
import Definitions.hex_10.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviSectionIsotropicFrame
import Definitions.hex_71.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicFrameDecompositionSubgroupProperties
import Definitions.hex_60.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLeviNormalizesRadicalProperties
import Definitions.hex_61.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemidirectHaarMeasureProduct
import Definitions.hex_23.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MulVecCEApply
import Definitions.hex_40.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSkewA
import Definitions.hex_75.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviConjScalarIdeleUnipotentCoordinates
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_8d.hex_cc.Thm_P2M_GlobalTheory_UnitarySplit_cT_smul__0f5a42997ef6

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT bc)
open GlobalTheory.ResidueEisenstein.ModConj
noncomputable section
open GlobalTheory GlobalTheory.ResidueEisenstein GlobalTheory.ResidueEisenstein.LeviConj
open GlobalTheory.SphEis GlobalTheory.SphEis.UnipCrd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_ResidueEisenstein_LeviConj_cT_smul__d8511151e6fc (s : AF F ⊗[F] E →+* AF F ⊗[F] E) {p q : Type} (a : AF F ⊗[F] E) (M : Matrix p q (AF F ⊗[F] E)) :
    cT s (a • M) = s a • cT s M := by sorry

alias «GlobalTheory».«ResidueEisenstein».«LeviConj».«cT_smul'» := P2M_GlobalTheory_ResidueEisenstein_LeviConj_cT_smul__d8511151e6fc
