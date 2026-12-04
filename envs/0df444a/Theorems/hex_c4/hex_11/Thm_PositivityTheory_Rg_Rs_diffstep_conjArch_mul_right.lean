-- Prove2me | Theorems.hex_c4.hex_11.Thm_PositivityTheory_Rg_Rs_diffstep_conjArch_mul_right
-- name    : PositivityTheory.Rg.Rs.diffstep.conjArch_mul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:02:43.971761+00:00
-- url     : https://prove2.me/theorems/c41155b3-776b-5aa4-9898-ba1b1baeb471
-- title:
--   diffstep: conj Arch mul right
-- statement:
--   The diffstep construction uses the conj Arch mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConjugationDifferences/ExistsNormConjArchLe.lean#L16-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/ConjugationDifferences/ExistsNormConjArchLe.lean#L16-L28

import Mathlib
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_59.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ConjugationDifferences_ExistsNormConjArchLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Pointwise
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
  GroundTheory.Automorphic.CuspidalSpectrum
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.diffstep
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.diffstep.conjArch_mul_right {r : ℕ} (y q : AdelicGLn.AdelicGL K n) (P : UPos n r → 𝔸[K]) :
    conjArch K n (y * q) P =
      archMat K n ((q⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * conjArch K n y P *
        archMat K n (q : Matrix (Fin n) (Fin n) 𝔸[K]) := by sorry
