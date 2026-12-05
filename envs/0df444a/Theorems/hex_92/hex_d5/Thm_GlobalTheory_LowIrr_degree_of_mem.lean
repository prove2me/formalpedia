-- Prove2me | Theorems.hex_92.hex_d5.Thm_GlobalTheory_LowIrr_degree_of_mem
-- name    : GlobalTheory.LowIrr.degree_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:47:21.284039+00:00
-- url     : https://prove2.me/theorems/92d50bb4-e439-5f80-a214-3958172ad3c8
-- title:
--   Low Irr: degree of mem
-- statement:
--   The Low Irr construction uses the degree of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L52-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFockAct1Diag.lean#L52-L83

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_ef.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFockAct1Diag
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH
noncomputable section
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.degree_of_mem {P Q R S : ℕ} {x : ℚ} {k k' : ℕ} (hx : x - cPair R S = k) (hx' : x + cPair R S = k')
    {f : Pol P Q R S} (hf : f ∈ GlobalTheory.KFixIrr.chiOne P Q R S x) {α : Ln P Q R S →₀ ℕ} (hα : α ∈ f.support) :
    α.degree = P * k + Q * k' + 2 * ((∑ i : Fin P, ∑ d : Fin S, α (Sum.inl i, Sum.inr d)) +
      ∑ j : Fin Q, ∑ c : Fin R, α (Sum.inr j, Sum.inl c)) := by sorry
