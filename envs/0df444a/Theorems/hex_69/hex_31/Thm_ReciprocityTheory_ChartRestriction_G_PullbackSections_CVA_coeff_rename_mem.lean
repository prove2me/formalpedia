-- Prove2me | Theorems.hex_69.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_coeff_rename_mem
-- name    : ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.coeff_rename_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:04:48.079881+00:00
-- url     : https://prove2.me/theorems/693184d7-cba4-5d37-b586-eb309241d68c
-- title:
--   CVA: coeff rename mem
-- statement:
--   The CVA construction uses the coeff rename mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/CmHostUnitAddConjEqOne.lean#L117-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/PullbackSections/HolomorphicFamilies/CmHostUnitAddConjEqOne.lean#L117-L127

import Definitions.hex_0e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ChartValueIntegralGood
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexConjugate WithZero
open MvPolynomial
variable {T : Type} {r : T → ℕ} {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.G.PullbackSections.CVA.coeff_rename_mem {k : Type} [CommRing k] (S : Subring k) (P : MvPolynomial (Letter T r n) k)
    (hP : ∀ m, P.coeff m ∈ S) (mo : (Σ σ : T, Fin (r σ)) × Fin n →₀ ℕ) :
    (rename (lEq (T := T) (r := r) (n := n)) P).coeff mo ∈ S := by sorry
