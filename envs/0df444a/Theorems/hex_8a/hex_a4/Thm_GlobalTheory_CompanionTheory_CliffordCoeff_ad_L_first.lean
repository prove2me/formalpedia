-- Prove2me | Theorems.hex_8a.hex_a4.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_ad_L_first
-- name    : GlobalTheory.CompanionTheory.CliffordCoeff.ad_L_first
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:54:15.674205+00:00
-- url     : https://prove2.me/theorems/8aa468b8-b21c-576a-bf01-21809ee076e2
-- title:
--   Clifford Coeff: ad L first
-- statement:
--   The Clifford Coeff construction uses the ad L first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L180-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L180-L198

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

theorem GlobalTheory.CompanionTheory.CliffordCoeff.ad_L_first
    (hLc : ∀ a b a' b', Commute (L a b) (c a' b'))
    (hLL : ∀ a b, L p q * L a b - L a b * L p q
      = (if q = a then L p b else 0) - (if b = p then L a q else 0)) :
    L p q * (∑ a, ∑ b, L a b * c a b) - (∑ a, ∑ b, L a b * c a b) * L p q
      = ∑ b, L p b * c q b - ∑ a, L a q * c a p := by sorry
