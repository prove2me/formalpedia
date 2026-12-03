-- Prove2me | Theorems.hex_69.hex_16.Thm_P2M_GlobalTheory_ProjSpace_linear__preimage_chart_of_notMem_c88b98e7e353
-- name    : P2M_GlobalTheory_ProjSpace_linear__preimage_chart_of_notMem_c88b98e7e353
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:20.853482+00:00
-- url     : https://prove2.me/theorems/6916ee8e-5c8e-5e3c-b4d6-5dcfa4b93fff
-- title:
--   P2 M Global Theory Proj Space linear  preimage chart of not Mem c88b98e7e353: P2 M Global Theory Proj Space linear  preimage chart of not Mem c88b98e7e353
-- statement:
--   The P2 M Global Theory Proj Space linear  preimage chart of not Mem c88b98e7e353 construction uses the P2 M Global Theory Proj Space linear  preimage chart of not Mem c88b98e7e353 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverCompOfIsClosedImmersion.lean#L598-L601
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/IsProjOverCompOfIsClosedImmersion.lean#L598-L601

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_60.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverOfIsPullback
import Definitions.hex_72.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionSigmaDesc
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG IsProjOver)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {N : ℕ} {A B : Type} [CommRing A] [CommRing B] {Y Z : Scheme.{0}}
variable (I : HomogeneousIdeal (grading R N))
variable (R) {M : ℕ} {e : Fin (N + 1) → Fin (M + 1)} (he : Function.Injective e)

theorem P2M_GlobalTheory_ProjSpace_linear__preimage_chart_of_notMem_c88b98e7e353 {k : Fin (M + 1)} (hk : k ∉ Set.range e) :
    linearι R he ⁻¹ᵁ chart R M k = ⊥ := by sorry

alias «GlobalTheory».«ProjSpace».«linearι_preimage_chart_of_notMem» := P2M_GlobalTheory_ProjSpace_linear__preimage_chart_of_notMem_c88b98e7e353
