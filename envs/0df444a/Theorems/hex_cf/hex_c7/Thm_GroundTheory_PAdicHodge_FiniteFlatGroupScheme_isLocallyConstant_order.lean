-- Prove2me | Theorems.hex_cf.hex_c7.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_isLocallyConstant_order
-- name    : GroundTheory.PAdicHodge.FiniteFlatGroupScheme.isLocallyConstant_order
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:48:27.326778+00:00
-- url     : https://prove2.me/theorems/cfc7aeb2-1302-4a28-8cc6-e7c3bc3f9ba3
-- title:
--   Finite Flat Group Scheme: is Locally Constant order
-- statement:
--   The Finite Flat Group Scheme construction uses the is Locally Constant order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L69-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FiniteFlat.lean#L69-L72

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
open GroundTheory.PAdicHodge.FiniteFlatGroupScheme
attribute [instance] commRing hopfAlgebra isCocomm finite projective
variable {R : Type u} [CommRing R]

theorem GroundTheory.PAdicHodge.FiniteFlatGroupScheme.isLocallyConstant_order (G : FiniteFlatGroupScheme.{u, v} R) :
    IsLocallyConstant G.order := by sorry
