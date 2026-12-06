-- Prove2me | Theorems.hex_4b.hex_71.Thm_GlobalTheory_QuantumMinorCharts_qminor_def
-- name    : GlobalTheory.QuantumMinorCharts.qminor_def
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T19:47:05.832824+00:00
-- url     : https://prove2.me/theorems/4b716b59-18d3-50ff-ba5e-a431eb9b6af4
-- title:
--   Quantum Minor Charts: qminor def
-- statement:
--   The Quantum Minor Charts construction uses the qminor def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L125-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CommuteOfMemZalg.lean#L125-L127

import Mathlib
import Definitions.hex_27.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CoreFinite
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b9.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommuteOfMemZalg
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.QuantumMinorCharts
open Equiv Formalism.REAL
variable {A : Type} [Ring A]
variable [Algebra ℂ A] {n : ℕ}

theorem GlobalTheory.QuantumMinorCharts.qminor_def (e : Fin n → Fin n → A) {t : ℕ} (I J : Fin t → Fin n) (u : ℂ) :
    qminor e I J u = ∑ σ : Perm (Fin t), ((Perm.sign σ : ℤ) : A) *
      (List.ofFn fun k : Fin t => Tm e (u - (k : ℕ)) (I (σ k)) (J k)).prod := by sorry
