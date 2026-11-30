-- Prove2me | Theorems.hex_c2.hex_fc.Thm_GlobalTheory_CompanionTheory_CliffordCoeff_ad_sub
-- name    : GlobalTheory.CompanionTheory.CliffordCoeff.ad_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:54:14.94896+00:00
-- url     : https://prove2.me/theorems/c2fcfdd5-8966-5bd3-b61a-043ed8f6700d
-- title:
--   Clifford Coeff: ad sub
-- statement:
--   The Clifford Coeff construction uses the ad sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/CanonicalAnticommutationRelationsConsequence.lean#L25-L27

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

theorem GlobalTheory.CompanionTheory.CliffordCoeff.ad_sub (x y z : R) :
    (x - y) * z - z * (x - y) = (x * z - z * x) - (y * z - z * y) := by sorry
