-- Prove2me | Theorems.hex_a0.hex_34.Thm_Formalism_MainNotions_NormalSetCounting_mem_span_list
-- name    : Formalism.MainNotions.NormalSetCounting.mem_span_list
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T17:16:11.805484+00:00
-- url     : https://prove2.me/theorems/a0347f09-c116-59cb-9874-558ca3ea94e8
-- title:
--   Normal Set Counting: mem span list
-- statement:
--   The Normal Set Counting construction uses the mem span list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/MemSpanList.lean#L29-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/MemSpanList.lean#L29-L51

import Definitions.hex_c3.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_CommPresIsoSub
import Definitions.hex_48.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_MemSpanList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.MainNotions.TestSideWords
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι]
  (E : ι → GLOps n K V) (ee : ι → (Fin n → ℤ) → Module.End K V)

theorem Formalism.MainNotions.NormalSetCounting.mem_span_list (hee : ∀ i mu, IsIsoProj (E i) mu (ee i mu))
    (hdec : ∀ i (G : V), ∃ T : Finset (Fin n → ℤ), G = ∑ mu ∈ T, ee i mu G ∧ ∀ mu, ee i mu G ∈ isoSub (E i) mu)
    (hcomm : ∀ i i' mu mu', ee i mu * ee i' mu' = ee i' mu' * ee i mu) (l : List ι) (y : V) :
    y ∈ Submodule.span K {x : V | ∃ lam : ι → Fin n → ℤ, ∀ i ∈ l, x ∈ isoSub (E i) (lam i)} := by sorry
