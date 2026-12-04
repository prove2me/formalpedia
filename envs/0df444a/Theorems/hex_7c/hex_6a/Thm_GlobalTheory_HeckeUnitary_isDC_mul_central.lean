-- Prove2me | Theorems.hex_7c.hex_6a.Thm_GlobalTheory_HeckeUnitary_isDC_mul_central
-- name    : GlobalTheory.HeckeUnitary.isDC_mul_central
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:53:34.173159+00:00
-- url     : https://prove2.me/theorems/7c6a6a45-2089-563f-bbe8-93c75bcbe76f
-- title:
--   Hecke Unitary: is DC mul central
-- statement:
--   The Hecke Unitary construction uses the is DC mul central property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeEigenvalueAtBaseFrame.lean#L32-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeEigenvalueAtBaseFrame.lean#L32-L50

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_1f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvalueInvEqStar
import Definitions.hex_a0.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralHeckeElementExistsStatement
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_1d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiscreteCountableGQ
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEigenvalueAtBaseFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.HeckeUnitary

theorem GlobalTheory.HeckeUnitary.isDC_mul_central {G : Type} [Group G] [DecidableEq G] (J : Subgroup G) {z α : G} (hz : ∀ g, Commute z g)
    {R : Finset G} (h : Bridge.IsDC J α R) : Bridge.IsDC J (α * z) (R.image (· * z)) := by sorry
