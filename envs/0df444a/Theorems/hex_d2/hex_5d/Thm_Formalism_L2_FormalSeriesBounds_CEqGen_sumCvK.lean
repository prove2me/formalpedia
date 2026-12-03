-- Prove2me | Theorems.hex_d2.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_sumCvK
-- name    : Formalism.L2.FormalSeriesBounds.CEqGen.sumCvK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:13:41.699053+00:00
-- url     : https://prove2.me/theorems/d25d51d6-a30d-5c5d-9cfe-28edd916fee6
-- title:
--   CEq Gen: sum Cv K
-- statement:
--   The CEq Gen construction uses the sum Cv K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives/SumAtOf.lean#L118-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives/SumAtOf.lean#L118-L143

import Definitions.hex_2d.hex_97.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqSum2
import Definitions.hex_52.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_SumAtOf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem Formalism.L2.FormalSeriesBounds.CEqGen.sumCvK {V : VF C} (X : RawChart C d I κ) (hA : AddM V X)
    (hlg0 : ∀ i, MvPowerSeries.constantCoeff (X.lg i) = 0)
    (hax : ∀ e : Fin 2 × κ →₀ ℕ, (∀ s ∈ e.support, s.1 ≠ 0) → MvPowerSeries.coeff e X.h = 0)
    {τ : Type} [Finite τ] {ι : Type} (s : Finset ι) (γ : ι → κ → MvPowerSeries τ C)
    (hγ : ∀ c, IsCvK V (γ c)) :
    ∃ Γ : κ → MvPowerSeries τ C, IsCvK V Γ ∧
      (∀ i, MvPowerSeries.subst Γ (X.lg i) = ∑ c ∈ s, MvPowerSeries.subst (γ c) (X.lg i)) ∧
      ∀ v : κ → C, (∀ i, V.Ge 0 (v i)) →
        IntS V (MvPowerSeries.subst Γ (X.sg v) - ∑ c ∈ s, MvPowerSeries.subst (γ c) (X.sg v)) := by sorry
