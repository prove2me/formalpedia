-- Prove2me | Theorems.hex_9a.hex_57.Thm_GlobalTheory_ScalarColsMinor_prod_ofFn_sum
-- name    : GlobalTheory.ScalarColsMinor.prod_ofFn_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:46:53.316895+00:00
-- url     : https://prove2.me/theorems/9a57d5f5-cb8e-5fb6-a4c8-d2edccb72a38
-- title:
--   Scalar Cols Minor: prod of Fn sum
-- statement:
--   The Scalar Cols Minor construction uses the prod of Fn sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AntisymProdEqSumQuantumMinor.lean#L65-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AntisymProdEqSumQuantumMinor.lean#L65-L71

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AntisymProdEqSumQuantumMinor
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.ScalarColsMinor

theorem GlobalTheory.ScalarColsMinor.prod_ofFn_sum {A : Type} [Ring A] [Algebra ℂ A] {m n : ℕ} (Q : Matrix (Fin m) (Fin n) ℂ)
    (T : Fin m → Fin n → A) :
    (List.ofFn fun k => ∑ d, Q k d • T k d).prod =
      ∑ d : Fin m → Fin n, (∏ k, Q k (d k)) • (List.ofFn fun k => T k (d k)).prod := by sorry
