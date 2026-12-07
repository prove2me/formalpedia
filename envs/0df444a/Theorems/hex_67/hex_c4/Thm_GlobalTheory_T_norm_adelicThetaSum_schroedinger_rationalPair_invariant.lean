-- Prove2me | Theorems.hex_67.hex_c4.Thm_GlobalTheory_T_norm_adelicThetaSum_schroedinger_rationalPair_invariant
-- name    : GlobalTheory.T.norm_adelicThetaSum_schroedinger_rationalPair_invariant
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:42:18.699434+00:00
-- url     : https://prove2.me/theorems/67c4d0f8-d9bc-56ea-99e8-888605e0abe0
-- title:
--   T: norm adelic Theta Sum schroedinger rational Pair invariant
-- statement:
--   The T construction uses the norm adelic Theta Sum schroedinger rational Pair invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormAdelicThetaSumSchroedingerRationalPairInvariStatement.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormAdelicThetaSumSchroedingerRationalPairInvariStatement.lean#L17-L20

import Mathlib
import Definitions.hex_7a.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormAdelicThetaSumSchroedingerRationalPairInvari
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatVecIff
import Definitions.hex_8f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormAdelicThetaSumSchroedingerRationalPairInvariStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Formalism.IndefR.Datum
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.norm_adelicThetaSum_schroedinger_rationalPair_invariant : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → ∀ (κ : Type) [Fintype κ] (Φ : (κ → AF F) → ℂ),
    ∀ γ ∈ GlobalTheory.WeilUnitaryTransport.ratPair F κ, ∀ w : (κ → AF F) × (κ → AF F),
      ‖GlobalTheory.WeilM.thetaSum F (GlobalTheory.WeilM.schr ψ (γ + w) Φ)‖ = ‖GlobalTheory.WeilM.thetaSum F (GlobalTheory.WeilM.schr ψ w Φ)‖ := by sorry
