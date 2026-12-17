-- Prove2me | Theorems.hex_89.hex_90.Thm_PositivityTheory_Rg_DzCong_CongruenceClosure_continuous_coeff_charpoly
-- name    : PositivityTheory.Rg.DzCong.CongruenceClosure.continuous_coeff_charpoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:08.074423+00:00
-- url     : https://prove2.me/theorems/89908af5-ef58-58a7-ae69-66dc1a57a98a
-- title:
--   Congruence Closure: continuous coeff charpoly
-- statement:
--   The Congruence Closure construction uses the continuous coeff charpoly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/TameCongruences/LocallyConstantOneCochain.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/TameCongruences/LocallyConstantOneCochain.lean#L40-L49

import Mathlib
import Definitions.hex_0f.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_TameCongruences_SupercuspidalNoUnipotentFixed
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_0f.hex_85.Def_Formalism_PadicSubsetSums_StableGradedCounts_DegreeOneSplit
import Definitions.hex_e9.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_TameCongruences_LocallyConstantOneCochain
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCong PositivityTheory.Rg.DzCong.CongruenceClosure

theorem PositivityTheory.Rg.DzCong.CongruenceClosure.continuous_coeff_charpoly {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] (n i : ℕ) :
    Continuous fun M : Matrix (Fin n) (Fin n) K => M.charpoly.coeff i := by sorry
