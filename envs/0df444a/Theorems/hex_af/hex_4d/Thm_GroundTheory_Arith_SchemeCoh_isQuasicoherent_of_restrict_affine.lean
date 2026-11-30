-- Prove2me | Theorems.hex_af.hex_4d.Thm_GroundTheory_Arith_SchemeCoh_isQuasicoherent_of_restrict_affine
-- name    : GroundTheory.Arith.SchemeCoh.isQuasicoherent_of_restrict_affine
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:52:23.907856+00:00
-- url     : https://prove2.me/theorems/af4d3105-7fa7-4f70-ba09-e328f31da559
-- title:
--   Scheme Coh: is Quasicoherent of restrict affine
-- statement:
--   The Scheme Coh construction uses the is Quasicoherent of restrict affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L129-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/PullbackCoherent.lean#L129-L133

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

theorem GroundTheory.Arith.SchemeCoh.isQuasicoherent_of_restrict_affine (M : Y.Modules) {ι : Type u} (V : ι → Y.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (hcov : iSup V = ⊤)
    (h : ∀ i, (M.restrict (V i).ι).IsQuasicoherent) : M.IsQuasicoherent := by sorry
