-- Prove2me | Theorems.hex_7c.hex_47.Thm_P2M_GroundTheory_Heights__Heights_CP_conj_conj_871199f56e31
-- name    : P2M_GroundTheory_Heights__Heights_CP_conj_conj_871199f56e31
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:20:51.042536+00:00
-- url     : https://prove2.me/theorems/7c470365-9584-58f5-b300-db1cb47962fd
-- title:
--   P2 M Ground Theory Heights  Heights CP conj conj 871199f56e31: P2 M Ground Theory Heights  Heights CP conj conj 871199f56e31
-- statement:
--   The P2 M Ground Theory Heights  Heights CP conj conj 871199f56e31 construction uses the P2 M Ground Theory Heights  Heights CP conj conj 871199f56e31 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexProjective.lean#L41-L47

import Mathlib
import Definitions.hex_fb.hex_4b.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjSpace
import Definitions.hex_44.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_ProjTopology
import Definitions.hex_48.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_ComplexProjective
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
open MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
noncomputable section
variable {N : ℕ}
open GroundTheory.Heights₂.Heights.CP

theorem P2M_GroundTheory_Heights__Heights_CP_conj_conj_871199f56e31 (v : CP N) : conj (conj v) = v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CP».«conj_conj» := P2M_GroundTheory_Heights__Heights_CP_conj_conj_871199f56e31
