-- Prove2me | Theorems.hex_85.hex_0f.Thm_Formalism_L2_Col_integral_of_firstUnfolding_ne_zero
-- name    : Formalism.L2.Col.integral_of_firstUnfolding_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:18:55.202268+00:00
-- url     : https://prove2.me/theorems/850fb200-2a84-50a7-a040-e23693c3ff92
-- title:
--   Col: integral of first Unfolding ne zero
-- statement:
--   The Col construction uses the integral of first Unfolding ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L61-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L61-L79

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Col.integral_of_firstUnfolding_ne_zero {n' c' n c : ℕ} (Ψ : Loc.SF E K (n' + c') (n + c)) (a : ℕ) (qq : E)
    (hsupp : ∀ y, Ψ y ≠ 0 → ∀ s l, IntAt P (qq ^ a * y (Pi.single s 1) l))
    (psi : E → K) (vals : Finset E) (wt : K) (xj : (Fin n' → E) →ₗ[E] (Fin n → E))
    (h : Loc.E1 (n' := n') (c' := c') (n := n) (c := c) psi vals wt Ψ xj ≠ 0) (s : Fin n') (l : Fin n) :
    IntAt P (qq ^ a * xj (Pi.single s 1) l) := by sorry
