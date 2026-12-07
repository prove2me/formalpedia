-- Prove2me | Theorems.hex_51.hex_f6.Thm_GlobalTheory_SeeSaw_Inh_posDef_neg_of_sig
-- name    : GlobalTheory.SeeSaw.Inh.posDef_neg_of_sig
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:15:35.96828+00:00
-- url     : https://prove2.me/theorems/51f62e31-1c8a-5303-85ec-ab6826a6ddbd
-- title:
--   Inh: pos Def neg of sig
-- statement:
--   The Inh construction uses the pos Def neg of sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsFinCombSingleZero.lean#L40-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/IsFinCombSingleZero.lean#L40-L62

import Mathlib
import Definitions.hex_8e.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_JointSmooth
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_6c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MapFinNeg
import Definitions.hex_71.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_PolarizationScalarImPos
import Definitions.hex_e9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemMulAAOfTrace
import Definitions.hex_c0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LiftsCart
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsFinCombSingleZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf
open scoped TensorProduct ComplexOrder MatrixOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SeeSaw GlobalTheory.SeeSaw.Inh
variable {D : D7}

theorem GlobalTheory.SeeSaw.Inh.posDef_neg_of_sig {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (h : Formalism.UG.HasSignature G 0 n) : (-G).PosDef := by sorry
