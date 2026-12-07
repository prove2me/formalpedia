-- Prove2me | Theorems.hex_67.hex_ce.Thm_GlobalTheory_DblSiegel_siegelRule_transport
-- name    : GlobalTheory.DblSiegel.siegelRule_transport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:16.251057+00:00
-- url     : https://prove2.me/theorems/67ce655b-cdde-56d9-a1be-d62b89448f99
-- title:
--   Dbl Siegel: siegel Rule transport
-- statement:
--   The Dbl Siegel construction uses the siegel Rule transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictToSubspaceRight.lean#L84-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictToSubspaceRight.lean#L84-L137

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagColsZero
import Definitions.hex_c1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledDarbouxCoordsCompatStatement
import Definitions.hex_19.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryBlockConjugateStatement
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceRight
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.DblSiegel

theorem GlobalTheory.DblSiegel.siegelRule_transport : ∀ (R E : Type) [CommRing R] [Invertible (2 : R)] [CommRing E] [Algebra R E] (c : E →ₐ[R] E) (C : TestClass R)
    (ψ : AddChar R ℂ) (ξ : E) (α β κ ν ν' : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ]
    [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] (JA : Matrix α α E) (JB : Matrix β β E)
    (d : Darboux (symp c ξ JA JB) κ) (χ : Eˣ →* Circle) (Cy : Matrix β ν E) (Cy' : Matrix β ν' E)
    (om : UG c JB →* Module.End ℂ ((κ → R) → ℂ)),
    IsSplitting C ψ d (actB c) om → SiegelRule c C ψ ξ JA JB d χ Cy om →
    ∀ (γ : UG c JB) (S : Matrix ν' ν E) (S' : Matrix ν ν' E),
      ((γ : GL β E) : Matrix β β E) * Cy = Cy' * S → S * S' = 1 → S' * S = 1 →
      SiegelRule c C ψ ξ JA JB d χ Cy' om := by sorry
