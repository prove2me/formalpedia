-- Prove2me | Theorems.hex_8f.hex_7b.Thm_GlobalTheory_MixWChar_exists_dbl_left
-- name    : GlobalTheory.MixWChar.exists_dbl_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:25:44.450259+00:00
-- url     : https://prove2.me/theorems/8f7b275b-1128-5a25-8614-b4c043be4eea
-- title:
--   Mix WChar: exists dbl left
-- statement:
--   The Mix WChar construction uses the exists dbl left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairTransfer.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPairTransfer.lean#L18-L36

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_11.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElementStatement
import Definitions.hex_2c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionStatement
import Definitions.hex_0a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairThirdStatement
import Definitions.hex_d3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairFourthStatement
import Definitions.hex_e0.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductSchwartzAdelicStatement
import Definitions.hex_02.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairTransfer
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixWChar

theorem GlobalTheory.MixWChar.exists_dbl_left {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A) {β : Type} [Fintype β] [DecidableEq β]
    (J : Matrix β β A) (g : UG c J) :
    ∃ gd : UG c (dbl J), ((gd : GL (β ⊕ β) A) : Matrix (β ⊕ β) (β ⊕ β) A) = Matrix.fromBlocks ((g : GL β A) : Matrix β β A) 0 0 1 := by sorry
