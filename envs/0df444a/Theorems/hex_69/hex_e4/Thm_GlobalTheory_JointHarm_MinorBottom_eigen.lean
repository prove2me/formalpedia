-- Prove2me | Theorems.hex_69.hex_e4.Thm_GlobalTheory_JointHarm_MinorBottom_eigen
-- name    : GlobalTheory.JointHarm.MinorBottom.eigen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:09:38.177739+00:00
-- url     : https://prove2.me/theorems/69e43894-01df-5b7d-9791-253dbe8e0981
-- title:
--   Minor Bottom: eigen
-- statement:
--   The Minor Bottom construction uses the eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMinorProductTranslateJointLowestWeight.lean#L151-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMinorProductTranslateJointLowestWeight.lean#L151-L223

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Definitions.hex_3e.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMinorProductTranslateJointLowestWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.MinorBottom

theorem GlobalTheory.JointHarm.MinorBottom.eigen (D : D7) (m n : ℕ) (ε : D.what₂.Tau → Fin m → Bool) (p q : D.what₂.Tau → ℕ)
    (ap am : D.what₂.Tau → ℕ → ℕ) (x₁ x₂ x₃ : D.what₂.Tau → ℤ) (hmn : m ≤ n) (hpq : ∀ τ, p τ + q τ = m)
    (hε : ∀ τ a, ε τ a = decide ((a : ℕ) < p τ)) (hap : ∀ τ a b, a ≤ b → b < p τ → ap τ b ≤ ap τ a)
    (ham : ∀ τ a b, a ≤ b → b < q τ → am τ b ≤ am τ a)
    (k : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (u : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ)
    (hk : ∀ τ, k τ ∈ GlobalTheory.Dec.KC (ε τ)) (hup : ∀ τ a b, k τ a b ≠ 0 → a ≤ b) (hk0 : ∀ τ a, k τ a a ≠ 0)
    (hu : ∀ τ, IsUnit (u τ) ∧ GlobalTheory.Dec.IsLo (u τ)) :
    fact ε x₁ x₂ x₃ k u
        (fact ε x₁ x₂ x₃ (fun τ => (revTail m (p τ)).permMatrix ℂ) 1 (delta p q ap am : PolF D m n)) =
      (∏ τ, (∏ a, k τ a a ^ wtK (p τ) (ap τ) (am τ) (x₁ τ) (x₂ τ) a) *
          ∏ j, u τ j j ^ wtU (p τ) (q τ) (ap τ) (am τ) (x₃ τ) j) •
        fact ε x₁ x₂ x₃ (fun τ => (revTail m (p τ)).permMatrix ℂ) 1 (delta p q ap am : PolF D m n) := by sorry
