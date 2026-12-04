-- Prove2me | Theorems.hex_9c.hex_f1.Thm_GlobalTheory_HeckeCompl_isDC_of_local
-- name    : GlobalTheory.HeckeCompl.isDC_of_local
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:48:41.851376+00:00
-- url     : https://prove2.me/theorems/9cf1b8e8-cf2c-5553-8a62-89ce5f289abc
-- title:
--   Hecke Compl: is DC of local
-- statement:
--   The Hecke Compl construction uses the is DC of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralHeckeElementExists.lean#L28-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralHeckeElementExists.lean#L28-L47

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_41.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiInvolutionOfChars
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAntiStatement
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_87.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGaloisConjugatesHeckeCharTrivialOnRealIdel
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_58.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulScalar
import Definitions.hex_41.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralHeckeElementExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.HeckeCompl
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt LamHat)
open Formalism.IndefR.Bridge (IsDC)
open scoped Matrix

theorem GlobalTheory.HeckeCompl.isDC_of_local {G : Type} [Group G] {J L : Subgroup G} {x : G} {R : Finset G} (hx : x ∈ L) (hR : ∀ γ ∈ R, γ ∈ L)
    (hs : ∀ k ∈ J, ∃ a ∈ J, ∃ b ∈ J, a ∈ L ∧ Commute x b ∧ k = a * b)
    (h1 : ∀ γ ∈ R, ∃ k₁ ∈ J ⊓ L, ∃ k₂ ∈ J ⊓ L, γ = k₁ * x * k₂)
    (h2 : ∀ y : G, (∃ k₁ ∈ J ⊓ L, ∃ k₂ ∈ J ⊓ L, y = k₁ * x * k₂) → ∃! γ, γ ∈ R ∧ γ⁻¹ * y ∈ J ⊓ L) : IsDC J x R := by sorry
