-- Prove2me | Theorems.hex_b7.hex_46.Thm_GlobalTheory_TypeBlockConj_rt_rt
-- name    : GlobalTheory.TypeBlockConj.rt_rt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:10:45.3466+00:00
-- url     : https://prove2.me/theorems/b746dd12-c949-5bb7-bcb4-42e7f2f4fa1a
-- title:
--   Type Block Conj: rt rt
-- statement:
--   The Type Block Conj construction uses the rt rt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjugatePlaceCompletionIsoTame.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjugatePlaceCompletionIsoTame.lean#L42-L43

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_78.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryTrivialOutsideSplitPlaceLocEq
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInner
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjSPV
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugateSplitPlaceEqConjugatePlaceAndEmbeddingStatement
import Definitions.hex_29.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugateSplitPlaceUnitaryLocEqTransposeInvStatement
import Definitions.hex_44.hex_72.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceUnitsCharacterEqOfAgreeOnFieldStatement
import Definitions.hex_b8.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceCompletionIsoPreservesValuationStatement
import Definitions.hex_0f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DiagUniformiserConjTransposeInvMemUpperParahoricStatement
import Definitions.hex_e3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_BlockCharacterEqInvAtTransposeInvLowerBlockDetStatement
import Definitions.hex_d7.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugatePlaceCompletionIsoTame
import Theorems.hex_d2.hex_68.Thm_GlobalTheory_CuspRep_RankOne_rt_rt
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_2d.hex_46.Thm_GlobalTheory_TypeOrthogonality_rt_rt
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.BlockType GlobalTheory.SplitWeil
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TypeBlockConj

theorem GlobalTheory.TypeBlockConj.rt_rt {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (a b : GAf L n) (f : GAf L n → W) (g : GAf L n) : NG.rt L n a (NG.rt L n b f) g = f (g * a * b) := by sorry
