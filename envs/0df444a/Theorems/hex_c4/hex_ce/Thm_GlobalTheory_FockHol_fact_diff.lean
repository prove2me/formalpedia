-- Prove2me | Theorems.hex_c4.hex_ce.Thm_GlobalTheory_FockHol_fact_diff
-- name    : GlobalTheory.FockHol.fact_diff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:04.967815+00:00
-- url     : https://prove2.me/theorems/c4ce451b-45fd-56ad-a8e2-3ed5a693b969
-- title:
--   Fock Hol: fact diff
-- statement:
--   The Fock Hol construction uses the fact diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L192-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FockActionsIsHolomorphicProductKRepFamily.lean#L192-L212

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjointStatement
import Definitions.hex_d6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockActionsIsHolomorphicProductKRepFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockHol
open Matrix
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical

theorem GlobalTheory.FockHol.fact_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z : E} {D : D7} {m n : ℕ}
    (ε : D.what₂.Tau → Fin m → Bool) (x₁ x₂ x₃ : D.what₂.Tau → ℤ)
    {k : E → D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ} {u : E → D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ}
    (hk : ∀ τ, k z τ ∈ GlobalTheory.Dec.KC (ε τ)) (hu : ∀ τ, IsUnit (u z τ))
    (dk : ∀ τ, EntryDiff (fun w => k w τ) z) (du : ∀ τ, EntryDiff (fun w => u w τ) z) (x y : PolF D m n) :
    DifferentiableAt ℂ (fun w => fockL x (fact ε x₁ x₂ x₃ (k w) (u w) y)) z := by sorry
