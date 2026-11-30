-- Prove2me | Theorems.hex_79.hex_7b.Thm_GlobalTheory_CompanionTheory_KWeightMajor_perm_weight
-- name    : GlobalTheory.CompanionTheory.KWeightMajor.perm_weight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T19:23:16.121886+00:00
-- url     : https://prove2.me/theorems/797bc33c-8ca5-4845-ac79-c7419337241c
-- title:
--   KWeight Major: perm weight
-- statement:
--   The KWeight Major construction uses the perm weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsPowEqZero.lean#L274-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsPowEqZero.lean#L274-L303

import Mathlib
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_53.hex_32.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactCasimirHighestWeight
import Definitions.hex_20.hex_d0.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantCompactSpan
import Definitions.hex_22.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_HighestWeightDifferencesNat
import Definitions.hex_f0.hex_d9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_InnerEqZeroOfWeight
import Definitions.hex_9c.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsPowEqZero
import Theorems.hex_bb.hex_1e.Thm_GlobalTheory_CompanionTheory_KLowSpan_inner_eq_zero_of_weight
import Theorems.hex_4a.hex_77.Thm_GlobalTheory_CompanionTheory_KLowSpan_kcomm_apply
import Theorems.hex_6d.hex_fe.Thm_GlobalTheory_CompanionTheory_KLowSpan_kstab_orthogonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Formalism.REAL (KHighest IsWeight CasK kSpan)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open GlobalTheory.CompanionTheory.KLowSpan (kcomm_apply inner_eq_zero_of_weight kstab_orthogonal)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KWeightMajor
variable {n : ℕ} {ε : Fin n → Bool} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {E : Fin n → Fin n → Module.End ℂ V}

theorem GlobalTheory.CompanionTheory.KWeightMajor.perm_weight (hF : KRel ε E) (hU : KUnit ε E) {L : Submodule ℂ V} [FiniteDimensional ℂ L]
    (hL : KStab ε E L) : ∀ (m : ℕ) (w : Equiv.Perm (Fin n)), w.support.card = m → (∀ c, ε (w c) = ε c) →
      ∀ {μ : Fin n → ℝ} {z : V}, z ∈ L → z ≠ 0 → IsWeight E μ z →
        ∃ z' ∈ L, z' ≠ 0 ∧ IsWeight E (μ ∘ w) z' := by sorry
