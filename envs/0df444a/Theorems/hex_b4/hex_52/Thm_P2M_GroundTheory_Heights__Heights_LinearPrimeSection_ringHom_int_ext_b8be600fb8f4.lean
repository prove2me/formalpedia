-- Prove2me | Theorems.hex_b4.hex_52.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ringHom_int_ext_b8be600fb8f4
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ringHom_int_ext_b8be600fb8f4
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:50.305383+00:00
-- url     : https://prove2.me/theorems/b45223b1-5d25-5277-85a4-d715ad9251bd
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Section ring Hom int ext b8be600fb8f4: P2 M Ground Theory Heights  Heights Linear Prime Section ring Hom int ext b8be600fb8f4
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Section ring Hom int ext b8be600fb8f4 construction uses the P2 M Ground Theory Heights  Heights Linear Prime Section ring Hom int ext b8be600fb8f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L35-L39

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ringHom_int_ext_b8be600fb8f4 {A : Type*} [CommRing A] {T : Type} (f g : MRing (stackedBlocks T) →+* A)
    (h : ∀ i, f (X i) = g (X i)) : f = g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeSection».«ringHom_int_ext» := P2M_GroundTheory_Heights__Heights_LinearPrimeSection_ringHom_int_ext_b8be600fb8f4
