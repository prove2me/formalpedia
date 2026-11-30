-- Prove2me | Theorems.hex_82.hex_03.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_restrict_fromSpec
-- name    : GroundTheory.Arith.SchemeCoh.isQuasicoherent_restrict_fromSpec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:43:09.390858+00:00
-- url     : https://prove2.me/theorems/82036f90-15e9-5215-86d0-ec298c08ecda
-- title:
--   Scheme Coh: is Quasicoherent restrict from Spec
-- statement:
--   The Scheme Coh construction uses the is Quasicoherent restrict from Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L119-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L119-L127

import Mathlib
import Definitions.hex_e6.hex_ff.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_Annihilator
import Definitions.hex_f1.hex_cc.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackUnit
import Definitions.hex_83.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackCoherent
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict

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
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {X Y : Scheme.{u}}

theorem GroundTheory.Arith.SchemeCoh.isQuasicoherent_restrict_fromSpec (M : Y.Modules) {V : Y.Opens} (hV : IsAffineOpen V)
    (h : (M.restrict V.ι).IsQuasicoherent) : (M.restrict hV.fromSpec).IsQuasicoherent := by sorry
