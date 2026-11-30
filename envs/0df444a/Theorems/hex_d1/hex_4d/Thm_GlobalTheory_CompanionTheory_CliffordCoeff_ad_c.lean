-- Prove2me | Theorems.hex_d1.hex_4d.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_ad_c
-- name    : GlobalTheory.CompanionTheory.CliffordCoeff.ad_c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:54:19.56217+00:00
-- url     : https://prove2.me/theorems/d14d3e91-3c1a-5411-a48a-75a55da3050f
-- title:
--   Clifford Coeff: ad c
-- statement:
--   The Clifford Coeff construction uses the ad c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L72-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L72-L108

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

theorem GlobalTheory.CompanionTheory.CliffordCoeff.ad_c
    (hc : ∀ a b a' b', c a b * c a' b' + c a' b' * c a b = 0)
    (hcd : ∀ a b a' b', c a b * d a' b' + d a' b' * c a b = if a = a' ∧ b = b' ∧ τ a b then 1 else 0)
    (hcτ : ∀ a b, ¬τ a b → c a b = 0)
    (h1 : ∀ b, τ p b ↔ τ q b) (h2 : ∀ a, τ a p ↔ τ a q) (a b : Fin n) :
    (∑ r, d p r * c q r - ∑ r, d r q * c r p) * c a b
        - c a b * (∑ r, d p r * c q r - ∑ r, d r q * c r p)
      = (if q = b then c a p else 0) - (if p = a then c q b else 0) := by sorry
