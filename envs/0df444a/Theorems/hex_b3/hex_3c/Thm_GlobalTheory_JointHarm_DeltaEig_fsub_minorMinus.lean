-- Prove2me | Theorems.hex_b3.hex_3c.Thm_GlobalTheory_JointHarm_DeltaEig_fsub_minorMinus
-- name    : GlobalTheory.JointHarm.DeltaEig.fsub_minorMinus
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:09:51.165677+00:00
-- url     : https://prove2.me/theorems/b33c4145-27e6-5734-bfae-76d09e9d9d94
-- title:
--   Delta Eig: fsub minor Minus
-- statement:
--   The Delta Eig construction uses the fsub minor Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L171-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L171-L226

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.JointHarm.DeltaEig.fsub_minorMinus (ε : D.what₂.Tau → Fin m → Bool) (k : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ)
    (u : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ) (τ : D.what₂.Tau) (p s : ℕ) (hmn : m ≤ n) (hs : p + s ≤ m)
    (hε : ∀ a, ε τ a = decide ((a : ℕ) < p)) (hk0 : IsUnit (k τ))
    (hk : ∀ a b, k τ a b ≠ 0 → ((b : ℕ) < p → a ≤ b) ∧ (p ≤ (b : ℕ) → b ≤ a))
    (hu : IsUnit (u τ) ∧ GlobalTheory.Dec.IsLo (u τ)) :
    fsub ε k u (minorMinus τ p s : PolF D m n) =
      (∏ a ∈ Finset.range s, ((dg (k τ) (p + a))⁻¹ * dg (u τ) (n - 1 - a))) • (minorMinus τ p s : PolF D m n) := by sorry
