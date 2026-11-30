-- Prove2me | Theorems.hex_8a.hex_ac.Thm_GlobalTheory_CompanionTheory_LeviChain_ad_one
-- name    : GlobalTheory.CompanionTheory.LeviChain.ad_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:58:46.562253+00:00
-- url     : https://prove2.me/theorems/8aac7fa0-68be-586d-a162-8fead7fc6bde
-- title:
--   Levi Chain: ad one
-- statement:
--   The Levi Chain construction uses the ad one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithBoundary.lean#L174-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/LeviActionCommutesWithBoundary.lean#L174-L204

import Mathlib
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_67.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequenceStatement
import Definitions.hex_f9.hex_fb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LeviActionCommutesWithBoundary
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviChain
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {lev : Fin n → ℕ} {x : Cn n V}

theorem GlobalTheory.CompanionTheory.LeviChain.ad_one (hm : Monotone lev) {p q : Fin n} (hpq : lev p = lev q) (hx : x ∈ SU V lev) :
    ∑ i : Pos n, ∑ k : Pos n, (if q = i.1.1 ∧ k.1 = (p, i.1.2) then (1 : ℂ) else 0) • cre k (ann i x) =
      ∑ r, dT lev p r (cT lev q r x) := by sorry
