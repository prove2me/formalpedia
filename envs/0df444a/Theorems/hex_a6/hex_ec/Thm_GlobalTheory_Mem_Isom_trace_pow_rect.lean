-- Prove2me | Theorems.hex_a6.hex_ec.Thm_GlobalTheory_Mem_Isom_trace_pow_rect
-- name    : GlobalTheory.Mem.Isom.trace_pow_rect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:46:28.074653+00:00
-- url     : https://prove2.me/theorems/a6ec2778-df56-5a40-a001-53f2d6b4521a
-- title:
--   Isom: trace pow rect
-- statement:
--   The Isom construction uses the trace pow rect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandOperatorCommutesIsometry.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GelfandOperatorCommutesIsometry.lean#L14-L24

import Mathlib
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm
import Definitions.hex_56.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TracePowEq
import Definitions.hex_82.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorCommutesIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom

theorem GlobalTheory.Mem.Isom.trace_pow_rect {A : Type} [Ring A] [Algebra ℂ A] {n m : ℕ} (E : Fin n → Fin n → A) (E' : Fin m → Fin m → A)
    (P : Matrix (Fin m) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin m) ℂ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (h : ∀ a b, E' a b = ∑ c, ∑ d, (Q c a * P b d) • E c d) (k : ℕ) :
    ∑ c, (Matrix.of E' ^ k) c c = ∑ c, (Matrix.of E ^ k) c c := by sorry
