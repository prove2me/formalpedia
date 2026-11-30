-- Prove2me | Theorems.hex_c4.hex_de.Thm_ReciprocityTheory_AnForm_R_WData_ringKrullDim_stalk_off
-- name    : ReciprocityTheory.AnForm.R.WData.ringKrullDim_stalk_off
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:28:00.173904+00:00
-- url     : https://prove2.me/theorems/c4de476e-2a0c-5f2f-8b39-7238108aa4c5
-- title:
--   WData: ring Krull Dim stalk off
-- statement:
--   The WData construction uses the ring Krull Dim stalk off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/NeZeroOfSpanEqMaximalIdeal.lean#L121-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/AnalyticForms/RegularLocalRings/NeZeroOfSpanEqMaximalIdeal.lean#L121-L142

import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsClosedOfChartIdeal
import Definitions.hex_2c.hex_92.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_RingKrullDimLocRingEqOfMinimalPrime
import Definitions.hex_07.hex_ae.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_NeZeroOfSpanEqMaximalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory IsLocalRing
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P D : Ideal (MvPolynomial (Σ k, ι k) ℂ)} {hP : IsMultiHomogIdeal P}
set_option backward.isDefEq.respectTransparency.types false

theorem ReciprocityTheory.AnForm.R.WData.ringKrullDim_stalk_off (w : WData P D hP) (e : ℕ)
    (hdim : ∀ (p : (k : K) → ι k) (z : (Σ k, ι k) → ℂ), (∀ h ∈ chartIdeal P p, eval z h = 0) →
      ringKrullDim (chartLocRing P p z) = e)
    (y : w.M) (hy : w.π.base y.1 ∉ (projB P D hP : Set (projX P hP))) :
    ringKrullDim (w.W.presheaf.stalk y.1) = e := by sorry
