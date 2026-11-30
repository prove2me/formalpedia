-- Prove2me | Theorems.hex_bf.hex_b6.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_ad_triple
-- name    : GlobalTheory.CompanionTheory.CliffordCoeff.ad_triple
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:54:16.010037+00:00
-- url     : https://prove2.me/theorems/bfb64502-88f1-5c5e-b9bf-7d871b15290a
-- title:
--   Clifford Coeff: ad triple
-- statement:
--   The Clifford Coeff construction uses the ad triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L110-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L110-L159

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

theorem GlobalTheory.CompanionTheory.CliffordCoeff.ad_triple (A : R)
    (hAd : ∀ a e, A * d a e - d a e * A
      = (if q = a then d p e else 0) - (if p = e then d a q else 0))
    (hAc : ∀ a b, A * c a b - c a b * A
      = (if q = b then c a p else 0) - (if p = a then c q b else 0)) :
    A * (∑ a, ∑ b, ∑ e, d a e * c b e * c a b) - (∑ a, ∑ b, ∑ e, d a e * c b e * c a b) * A
      = 0 := by sorry
