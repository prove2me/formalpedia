-- Prove2me | Theorems.hex_a6.hex_cf.Thm_ReciprocityTheory_MultiplicativeHeights_relIndex_span_comb
-- name    : ReciprocityTheory.MultiplicativeHeights.relIndex_span_comb
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:13:51.914265+00:00
-- url     : https://prove2.me/theorems/a6cfc263-995a-495d-9c55-cdc8cae77eb0
-- title:
--   Multiplicative Heights: rel Index span comb
-- statement:
--   The Multiplicative Heights construction uses the rel Index span comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegBB.lean#L9-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SemiDegBB.lean#L9-L60

import Definitions.hex_c5.hex_fe.Def_ReciprocityTheory_SemistableReduction_SemiDegBA
import Definitions.hex_33.hex_81.Def_ReciprocityTheory_SemistableReduction_SemiDegBB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix NumberField

theorem ReciprocityTheory.MultiplicativeHeights.relIndex_span_comb {K : Type} [Field K] [NumberField K] {r k : ℕ}
    (b : Fin k → Fin r → K) (hb : LinearIndependent K b) (M : Matrix (Fin k) (Fin k) (𝓞 K))
    (hM : M.det ≠ 0) :
    (((Submodule.span (𝓞 K) (Set.range (fun j => ∑ i, M i j • b i))).toAddSubgroup.relIndex
      (Submodule.span (𝓞 K) (Set.range b)).toAddSubgroup : ℕ) : ℤ) = |Algebra.norm ℤ M.det| := by sorry
