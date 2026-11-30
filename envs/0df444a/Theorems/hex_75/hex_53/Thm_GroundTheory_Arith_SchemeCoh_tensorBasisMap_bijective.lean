-- Prove2me | Theorems.hex_75.hex_53.Thm_GroundTheory_Arith_SchemeCoh_tensorBasisMap_bijective
-- name    : GroundTheory.Arith.SchemeCoh.tensorBasisMap_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:59:08.783797+00:00
-- url     : https://prove2.me/theorems/75531718-feed-5656-8ace-306b25ac2796
-- title:
--   Scheme Coh: tensor Basis Map bijective
-- statement:
--   The Scheme Coh construction uses the tensor Basis Map bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/IsQuasicoherentTensorOfInvertible.lean#L93-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProjectiveCohomology/IsQuasicoherentTensorOfInvertible.lean#L93-L156

import Mathlib
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_98.hex_fb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_InvertibleDual
import Definitions.hex_d4.hex_ba.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_IsQuasicoherentTensorOfInvertible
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
variable {X : Scheme.{u}}
variable {M M' L : X.Modules} {U V : X.Opens} {s : ((preMod X).obj L).obj (op U)}

theorem GroundTheory.Arith.SchemeCoh.tensorBasisMap_bijective (hs : IsBasisOn ((preMod X).obj L) U s) (h : V ≤ U) :
    Function.Bijective (tensorBasisMap M L s h) := by sorry
