-- Prove2me | Theorems.hex_88.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CayleyIndepA_coef_conj
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA.coef_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:30:07.655269+00:00
-- url     : https://prove2.me/theorems/88e4be35-7782-5bae-8047-84d984d4011d
-- title:
--   Cayley Indep A: coef conj
-- statement:
--   The Cayley Indep A construction uses the coef conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/CayleyIndepA.lean#L118-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/SpectralGap/CayleyIndepA.lean#L118-L123

import Definitions.hex_57.hex_1b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_NonvanishingHypotheses
import Definitions.hex_52.hex_65.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndepA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (σ₁ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) {a b : Matrix (Fin n) (Fin n) ℂ}
  (hrep : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ₁)
  (hab : a * b = 1) (hba : b * a = 1) (ha : a ∈ Formalism.REAL.Kset ε) (hb : b ∈ Formalism.REAL.Kset ε)
include hrep hab ha hb

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CayleyIndepA.coef_conj (v w : H) :
    Formalism.MainNotions.S.coefOn (ε := ε) (fun g => σ₁ (b * g * a)) v w = Formalism.MainNotions.S.coefOn (ε := ε) σ₁ (σ₁ a v) (σ₁ a w) := by sorry
