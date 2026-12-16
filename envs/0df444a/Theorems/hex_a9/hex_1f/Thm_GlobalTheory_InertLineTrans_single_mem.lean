-- Prove2me | Theorems.hex_a9.hex_1f.Thm_GlobalTheory_InertLineTrans_single_mem
-- name    : GlobalTheory.InertLineTrans.single_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:01:42.39367+00:00
-- url     : https://prove2.me/theorems/a91f70a7-7bd4-5e21-9c42-4e2bd4476355
-- title:
--   Inert Line Trans: single mem
-- statement:
--   The Inert Line Trans construction uses the single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaNonsplitIsotropicLine.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaNonsplitIsotropicLine.lean#L47-L50

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_20.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactFixesVacuumNonsplit
import Definitions.hex_49.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalFieldDataExists
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_XmApply
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameAdelicLatticeAtFinitePlaceOfInert
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceUnramifiedSkewSpace
import Definitions.hex_55.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHomFrameConjugationAtPlace
import Definitions.hex_25.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeStabilizerOfFrameConjIntegral
import Definitions.hex_04.hex_f1.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNormSurjectivity_MemMaxVAIff
import Definitions.hex_0f.hex_31.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNormSurjectivity_WittFN
import Definitions.hex_ee.hex_7d.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNormSurjectivity_WittHS
import Definitions.hex_1d.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaNonsplitIsotropicLine
import Theorems.hex_08.hex_33.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_single_mem
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_a0.hex_32.Thm_GlobalTheory_PlaceDiv_single_mem
import Theorems.hex_f3.hex_79.Thm_GlobalTheory_SplitCoord_single_mem
import Theorems.hex_36.hex_ff.Thm_GlobalTheory_TriangleRows_single_mem
import Theorems.hex_81.hex_c2.Thm_GlobalTheory_UnitarySwap_single_mem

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.InertLineTrans
open Formalism.UG Formalism.IndefR.LocBrg
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.InertLineTrans.single_mem (j : Fin n) : (Pi.single j 1 : Fin n → L) ∈ intCols L n := by sorry
