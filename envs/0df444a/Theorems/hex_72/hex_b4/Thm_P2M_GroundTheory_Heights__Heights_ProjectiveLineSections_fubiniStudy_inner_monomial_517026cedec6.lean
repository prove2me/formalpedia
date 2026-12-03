-- Prove2me | Theorems.hex_72.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_fubiniStudy_inner_monomial_517026cedec6
-- name    : P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_fubiniStudy_inner_monomial_517026cedec6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:32:47.751208+00:00
-- url     : https://prove2.me/theorems/72b4d5b0-7c00-52e5-9615-5da88891f10d
-- title:
--   P2 M Ground Theory Heights  Heights Projective Line Sections fubini Study inner monomial 517026cedec6: P2 M Ground Theory Heights  Heights Projective Line Sections fubini Study inner monomial 517026ce
-- statement:
--   The P2 M Ground Theory Heights  Heights Projective Line Sections fubini Study inner monomial 517026cedec6 construction uses the P2 M Ground Theory Heights  Heights Projective Line Sections fubini Study inner monomial 517026cedec6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MonomialBases/ProjectiveLineSections.lean#L71-L80

import Mathlib
import Definitions.hex_82.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_b1.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_MonomialBases_ProjectiveLineSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry NumberField TensorProduct GroundTheory.Arith.SchemeCoh Matrix
open ProjScheme SectionsLatticeFS
noncomputable section
open GroundTheory.Heights₂.Heights.ProjectiveLineSections
variable (hfin : SectionsLattice.Finite.Statement) (hl2 : SectionsLattice.L2.Statement)
  (hflat : PNFlat.Statement.{0}) (hred : PNReduced.Statement.{0})
  (hf : FSContinuousFrame.Statement.{0}) (hc : FSNormConj.Statement.{0})
  (hs : FSFullSupport.Statement) (hci : FSConjInvariant.Statement)

theorem P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_fubiniStudy_inner_monomial_517026cedec6 (hm : L2MonomialOrthogonality.Statement) (n : ℕ) (σ : ℚ →+* ℂ) (a b : Fin 2 →₀ ℕ)
    (ha : a.degree = n) (hb : b.degree = n) :
    fubiniStudyL2Inner ℚ n (CP.fsMeasure 1) σ
        ((1 : ComplexAt σ) ⊗ₜ[𝓞 ℚ] polySection (monomial_mem_grading (A := 𝓞 ℚ) a ha))
        ((1 : ComplexAt σ) ⊗ₜ[𝓞 ℚ] polySection (monomial_mem_grading (A := 𝓞 ℚ) b hb)) =
      if a = b then
        (((∏ i, ((a i).factorial : ℝ)) * (Nat.factorial 1) / (n + 1).factorial : ℝ) : ℂ)
      else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjectiveLineSections».«fubiniStudy_inner_monomial» := P2M_GroundTheory_Heights__Heights_ProjectiveLineSections_fubiniStudy_inner_monomial_517026cedec6
