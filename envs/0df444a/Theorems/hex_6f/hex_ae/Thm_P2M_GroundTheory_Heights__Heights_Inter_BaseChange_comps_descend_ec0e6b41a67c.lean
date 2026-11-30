-- Prove2me | Theorems.hex_6f.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comps_descend_ec0e6b41a67c
-- name    : P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comps_descend_ec0e6b41a67c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T08:13:55.71462+00:00
-- url     : https://prove2.me/theorems/6fae1ee6-32b7-40a0-8dcd-de4ae1d0ea15
-- title:
--   P2 M Ground Theory Heights  Heights Inter Base Change comps descend ec0e6b41a67c: P2 M Ground Theory Heights  Heights Inter Base Change comps descend ec0e6b41a67c
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Base Change comps descend ec0e6b41a67c construction uses the P2 M Ground Theory Heights  Heights Inter Base Change comps descend ec0e6b41a67c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L155-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PBaseChange.lean#L155-L205

import Mathlib
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LengthLocalizedModuleQuotient
import Definitions.hex_d9.hex_5d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_LocalMultRadical
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomogIdeal IsMultiProjPrime)
noncomputable section
open BaseChange
open GroundTheory.Heights₂.Heights.Inter.BaseChange
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comps_descend_ec0e6b41a67c {P0 : Ideal (MRing ι ℚ)} {e : ℕ} (hP : IsProjVarQ P0 (e + 1))
    {s : MRing ι ℚ} (hsP : s ∉ P0) {Z Wa : Ideal (MRing ι ℂ)}
    (hZ : Z ∈ (extC P0).minimalPrimes) (hWa : Wa ∈ comps Z (sC s)) :
    Wa.comap (MvPolynomial.map (algebraMap ℚ ℂ)) ∈ comps P0 s ∧
      Wa ∈ (extC (Wa.comap (MvPolynomial.map (algebraMap ℚ ℂ)))).minimalPrimes := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«BaseChange».«comps_descend» := P2M_GroundTheory_Heights__Heights_Inter_BaseChange_comps_descend_ec0e6b41a67c
