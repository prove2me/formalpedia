-- Prove2me | Theorems.hex_79.hex_5a.Thm_GlobalTheory_PMon_Ram_sq_mul_not_mem_maxIdeal_pow
-- name    : GlobalTheory.PMon.Ram.sq_mul_not_mem_maxIdeal_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:24:38.396266+00:00
-- url     : https://prove2.me/theorems/795a21b0-a57c-5658-9584-033ea8040cd6
-- title:
--   Ram: sq mul not mem max Ideal pow
-- statement:
--   The Ram construction uses the sq mul not mem max Ideal pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SqMulNotMemMaximalIdealPowThreeMul.lean#L9-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SqMulNotMemMaximalIdealPowThreeMul.lean#L9-L51

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_90.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqMulNotMemMaximalIdealPowThreeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram
open IsDiscreteValuationRing

theorem GlobalTheory.PMon.Ram.sq_mul_not_mem_maxIdeal_pow :
    ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (p e : ℕ) (c : ℤ),
      p.Prime → 0 < e → OrdIs F p e → ¬ (p : ℤ) ∣ c →
      ∀ w ∈ 𝓂[F] ^ (3 * e), ((w : 𝒪[F]) : F) ≠ (p : F) ^ 2 * (c : F) := by sorry
