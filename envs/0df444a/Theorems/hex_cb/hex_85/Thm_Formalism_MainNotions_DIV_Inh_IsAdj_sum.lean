-- Prove2me | Theorems.hex_cb.hex_85.Thm_Formalism_MainNotions_DIV_Inh_IsAdj_sum
-- name    : Formalism.MainNotions.DIV.Inh.IsAdj.sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:03:45.186053+00:00
-- url     : https://prove2.me/theorems/cb85e17c-bb14-4e24-8f2e-6195b25da9f0
-- title:
--   Is Adj: sum
-- statement:
--   The Is Adj construction uses the sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L525-L532
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/THProvA.lean#L525-L532

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
open MvPolynomial
variable {p q r s : ℕ}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (ι : Pol p q r s →ₗ[ℂ] H)
variable {ι}

theorem Formalism.MainNotions.DIV.Inh.IsAdj.sum {κ : Type} (t : Finset κ) {T T' : κ → Module.End ℂ (Pol p q r s)}
    (h : ∀ i ∈ t, IsAdj ι (T i) (T' i)) : IsAdj ι (∑ i ∈ t, T i) (∑ i ∈ t, T' i) := by sorry
