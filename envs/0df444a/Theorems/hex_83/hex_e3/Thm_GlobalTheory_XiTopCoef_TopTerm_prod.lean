-- Prove2me | Theorems.hex_83.hex_e3.Thm_GlobalTheory_XiTopCoef_TopTerm_prod
-- name    : GlobalTheory.XiTopCoef.TopTerm.prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T13:33:18.293357+00:00
-- url     : https://prove2.me/theorems/83e3cd59-9216-57d7-9a66-33aec90ce432
-- title:
--   Top Term: prod
-- statement:
--   The Top Term construction uses the prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeightedLeadingTermSplitZMinor.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/WeightedLeadingTermSplitZMinor.lean#L57-L62

import Mathlib
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX
import Definitions.hex_fa.hex_74.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedLeadingTermSplitZMinor
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col GlobalTheory.IndefiniteRowSideFullHecke.InterlacingEquivariance GlobalTheory.BranchFormula
noncomputable section
open GlobalTheory GlobalTheory.XiTopCoef
variable {σ A : Type} [CommRing A] (w : σ → ℕ)
variable {w}

theorem GlobalTheory.XiTopCoef.TopTerm.prod {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ A} {d : ι → σ →₀ ℕ} {c : ι → A}
    (h : ∀ i, TopTerm w (f i) (d i) (c i)) : TopTerm w (∏ i ∈ s, f i) (∑ i ∈ s, d i) (∏ i ∈ s, c i) := by sorry
