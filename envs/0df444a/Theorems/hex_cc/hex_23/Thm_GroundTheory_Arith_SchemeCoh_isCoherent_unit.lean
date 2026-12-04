-- Prove2me | Theorems.hex_cc.hex_23.Thm_GroundTheory_Arith_SchemeCoh_isCoherent_unit
-- name    : GroundTheory.Arith.SchemeCoh.isCoherent_unit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:14:37.991486+00:00
-- url     : https://prove2.me/theorems/cc23c73c-8c52-582e-9089-d979772c5a96
-- title:
--   Scheme Coh: is Coherent unit
-- statement:
--   The Scheme Coh construction uses the is Coherent unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FinitenessStep.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/FinitenessStep.lean#L28-L36

import Mathlib
import Definitions.hex_01.hex_a8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_IrreducibleImage
import Definitions.hex_67.hex_95.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RestrictIso
import Definitions.hex_70.hex_48.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SectionBasis
import Definitions.hex_89.hex_08.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_SectionTensor
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_a0.hex_de.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_RelativeSerre
import Definitions.hex_9c.hex_b9.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasExtInstances
import Definitions.hex_55.hex_4c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ExistsChow
import Definitions.hex_67.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_FinitenessStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver

theorem GroundTheory.Arith.SchemeCoh.isCoherent_unit (X : Scheme.{u}) : IsCoherent (𝟙_ X.Modules) := by sorry
