-- Prove2me | Theorems.hex_76.hex_98.Thm_P2M_GroundTheory_Heights__Heights_ProjScheme_smul_globalSections_def_e4935dbb8e65
-- name    : P2M_GroundTheory_Heights__Heights_ProjScheme_smul_globalSections_def_e4935dbb8e65
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T02:27:16.366129+00:00
-- url     : https://prove2.me/theorems/7698db05-9e08-5555-8308-4363fc037112
-- title:
--   P2 M Ground Theory Heights  Heights Proj Scheme smul global Sections def e4935dbb8e65: P2 M Ground Theory Heights  Heights Proj Scheme smul global Sections def e4935dbb8e65
-- statement:
--   The P2 M Ground Theory Heights  Heights Proj Scheme smul global Sections def e4935dbb8e65 construction uses the P2 M Ground Theory Heights  Heights Proj Scheme smul global Sections def e4935dbb8e65 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ReducedTensors.lean#L87-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ReducedTensors.lean#L87-L87

import Mathlib
import Definitions.hex_52.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HermitianLattice
import Definitions.hex_98.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_Statements
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Definitions.hex_63.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudy
import Definitions.hex_8d.hex_b6.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_PSpaceFinite
import Definitions.hex_5e.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_ReducedTensors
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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace MonoidalCategory MeasureTheory
  NumberField NumberField.ComplexEmbedding TensorProduct GroundTheory.Arith.SchemeCoh ComplexAt
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
attribute [instance] NormedBundle.instAddCommGroup NormedBundle.instModule NormedBundle.instFinite
  NormedBundle.instProjective
open GroundTheory.Heights₂.Heights.ProjScheme
variable {A : Type u} [CommRing A] {N : ℕ} (X : ProjScheme A N)

theorem P2M_GroundTheory_Heights__Heights_ProjScheme_smul_globalSections_def_e4935dbb8e65 (L : X.X.Modules) (a : A) (s : X.H0 L) : a • s = X.baseHom a • s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ProjScheme».«smul_globalSections_def» := P2M_GroundTheory_Heights__Heights_ProjScheme_smul_globalSections_def_e4935dbb8e65
