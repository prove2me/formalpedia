-- Prove2me | Theorems.hex_a0.hex_79.Thm_LateralTheory_EtaleTrace_Cov_homog_div_mem
-- name    : LateralTheory.EtaleTrace.Cov.homog_div_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:41.818352+00:00
-- url     : https://prove2.me/theorems/a07962bd-5156-52fa-a998-bf1fcd2268f9
-- title:
--   Cov: homog div mem
-- statement:
--   The Cov construction uses the homog div mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPfRing.lean#L9-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOutChartPfRing.lean#L9-L24

import Definitions.hex_6c.hex_dd.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPf
import Definitions.hex_ad.hex_8e.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov

theorem LateralTheory.EtaleTrace.Cov.homog_div_mem {k : Type} [Field k] {K : Type} [Field K] (κ : k →+* K) {N : ℕ} (w : Fin (N + 1) → K)
    (i : Fin (N + 1)) (_hi : w i ≠ 0) (R : Subring K) (hκ : ∀ c, κ c ∈ R) (hw : ∀ j, w j / w i ∈ R)
    (m : ℕ) (g : MvPolynomial (Fin (N + 1)) k) (hg : g.IsHomogeneous m) : eval₂ κ w g / w i ^ m ∈ R := by sorry
