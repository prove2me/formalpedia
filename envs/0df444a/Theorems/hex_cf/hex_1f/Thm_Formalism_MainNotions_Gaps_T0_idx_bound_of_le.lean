-- Prove2me | Theorems.hex_cf.hex_1f.Thm_Formalism_MainNotions_Gaps_T0_idx_bound_of_le
-- name    : Formalism.MainNotions.Gaps.T0.idx_bound_of_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:00:44.446214+00:00
-- url     : https://prove2.me/theorems/cf1f62d7-7271-508f-8158-3e640c2aad4a
-- title:
--   T0: idx bound of le
-- statement:
--   The T0 construction uses the idx bound of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L174-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LocalFormOfWeakForm.lean#L174-L216

import Definitions.hex_a7.hex_92.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ConclOfHyp
import Definitions.hex_6c.hex_b0.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LocalFormOfWeakForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.T0
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem Formalism.MainNotions.Gaps.T0.idx_bound_of_le (X : PJ D B P j) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T : ℕ)
    (la : HeightOneSpectrum (𝓞 B.KO)) (e : ℕ) (nu c : ℝ) (hT : 1 ≤ T) (hc : 0 ≤ c)
    (hTe : (T : ℝ) * nu ≤ (e : ℝ)) (L : LocDat X ka la) (hLat : InLat X ka la S wL wF T)
    (hExt : L.InExt) (hν : ∀ z, L.ν z ≤ nu + c * L.v z)
    (hint : ∀ z, ∃ m : ℤ, (L.ep z : ℝ) * L.ν z = m) (hep : ∀ z, 1 ≤ L.ep z)
    (hRes : L.InRes S wL wF T e) (hPts : L.InPts T e) (hLead : L.InLead)
    (U : Submodule (X.Kl la) ↥(WL X ka la)) :
    (Formalism.LatticeIndexTer.idx (X.Ol la) ↥(WL X ka la) (MW X ka la ⊓ U.restrictScalars (X.Ol la))
              (ThW X S ka wL wF T la ⊓ U.restrictScalars (X.Ol la)) : ℝ) ≤
      (e : ℝ) * (finrank (X.Kl la) U : ℝ) + L.err T c := by sorry
