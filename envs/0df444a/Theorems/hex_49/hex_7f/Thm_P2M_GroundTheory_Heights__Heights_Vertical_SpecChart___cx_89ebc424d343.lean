-- Prove2me | Theorems.hex_49.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecChart___cx_89ebc424d343
-- name    : P2M_GroundTheory_Heights__Heights_Vertical_SpecChart___cx_89ebc424d343
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:46:15.746558+00:00
-- url     : https://prove2.me/theorems/497f5e70-329a-433a-838c-6cccca3e4385
-- title:
--   P2 M Ground Theory Heights  Heights Vertical Spec Chart   cx 89ebc424d343: P2 M Ground Theory Heights  Heights Vertical Spec Chart   cx 89ebc424d343
-- statement:
--   The P2 M Ground Theory Heights  Heights Vertical Spec Chart   cx 89ebc424d343 construction uses the P2 M Ground Theory Heights  Heights Vertical Spec Chart   cx 89ebc424d343 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/VerticalDivisors/PSpecChartIso.lean#L201-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/VerticalDivisors/PSpecChartIso.lean#L201-L203

import Mathlib
import Definitions.hex_91.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSpecMax
import Definitions.hex_cf.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PChartDomain
import Definitions.hex_18.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_VerticalDivisors_PSpecChartIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Vertical
open MvPolynomial NumberField IsDedekindDomain
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Vertical.SpecChart
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (e : ℕ) (I : Ideal (MvPolynomial (Fin n) K))
  (j : Fin n)
variable (W : Ideal (MvPolynomial (Fin n) (𝓞 K)))
variable {I W}
variable {v : HeightOneSpectrum (𝓞 K)}
variable (𝔫 : Ideal (SecB e I v)) [𝔫.IsPrime]
variable {e j 𝔫}

theorem P2M_GroundTheory_Heights__Heights_Vertical_SpecChart___cx_89ebc424d343 (hj : toSecB e I v (X j) ∉ 𝔫) (l : Fin n) :
    Φ hj (cx e I j l) = algebraMap _ _ (toSecB e I v (X l)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Vertical».«SpecChart».«Φ_cx» := P2M_GroundTheory_Heights__Heights_Vertical_SpecChart___cx_89ebc424d343
