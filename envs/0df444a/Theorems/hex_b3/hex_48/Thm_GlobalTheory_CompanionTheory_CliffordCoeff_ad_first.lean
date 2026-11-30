-- Prove2me | Theorems.hex_b3.hex_48.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_ad_first
-- name    : GlobalTheory.CompanionTheory.CliffordCoeff.ad_first
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:54:20.190971+00:00
-- url     : https://prove2.me/theorems/b348c37a-adf3-581d-994f-175c3ffe2fc2
-- title:
--   Clifford Coeff: ad first
-- statement:
--   The Clifford Coeff construction uses the ad first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L161-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L161-L178

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset CompanionTheory.RgExh CompanionTheory.RgExh.U
open CompanionTheory.D.LK (Pos Cn ann cre lift bd om cpt allT LocFin)
open Formalism.REAL (GlRel KHighest IsWeight)
open CompanionTheory.D.DSIC (KUnit)
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CliffordCoeff
variable {R : Type} [Ring R]
variable {n : ℕ} {τ : Fin n → Fin n → Prop} [DecidableRel τ] {c d L : Fin n → Fin n → R}
  {p q : Fin n}

theorem GlobalTheory.CompanionTheory.CliffordCoeff.ad_first (A : R) (hAL : ∀ a b, A * L a b = L a b * A)
    (hAc : ∀ a b, A * c a b - c a b * A
      = (if q = b then c a p else 0) - (if p = a then c q b else 0)) :
    A * (∑ a, ∑ b, L a b * c a b) - (∑ a, ∑ b, L a b * c a b) * A
      = ∑ a, L a q * c a p - ∑ b, L p b * c q b := by sorry
