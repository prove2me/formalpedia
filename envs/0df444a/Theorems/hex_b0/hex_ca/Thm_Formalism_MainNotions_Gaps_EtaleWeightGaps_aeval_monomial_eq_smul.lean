-- Prove2me | Theorems.hex_b0.hex_ca.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_aeval_monomial_eq_smul
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.aeval_monomial_eq_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:17:25.969054+00:00
-- url     : https://prove2.me/theorems/b0ca8515-b091-4200-90ad-7de40a6bd442
-- title:
--   Etale Weight Gaps: aeval monomial eq smul
-- statement:
--   The Etale Weight Gaps construction uses the aeval monomial eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsCoeffOfMemSpan.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ExistsCoeffOfMemSpan.lean#L32-L34

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_9d.hex_6b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseJidPow
import Definitions.hex_09.hex_1c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ExistsCoeffOfMemSpan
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open MvPolynomial
variable {k K L : Type*} [CommRing k] [Field K] [CommRing L] [Algebra k L] [Algebra K L]
  {n δ : ℕ} (y : Fin n → L) (θ : Fin δ → L) (J : ℕ → Submodule K L) (Δ : Fin n → Derivation k L L)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.aeval_monomial_eq_smul (m : Fin n →₀ ℕ) (c : K) :
    aeval y (monomial m c) = c • aeval y (monomial m (1 : K)) := by sorry
