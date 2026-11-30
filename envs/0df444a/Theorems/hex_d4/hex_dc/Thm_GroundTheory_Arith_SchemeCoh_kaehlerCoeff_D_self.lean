-- Prove2me | Theorems.hex_d4.hex_dc.Thm_GroundTheory_Arith_SchemeCoh_kaehlerCoeff_D_self
-- name    : GroundTheory.Arith.SchemeCoh.kaehlerCoeff_D_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T12:57:42.6243+00:00
-- url     : https://prove2.me/theorems/d4dc79ff-f3da-466d-98d8-c60750d14869
-- title:
--   Scheme Coh: kaehler Coeff D self
-- statement:
--   The Scheme Coh construction uses the kaehler Coeff D self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/KaehlerPlace.lean#L192-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/KaehlerPlace.lean#L192-L193

import Mathlib
import Definitions.hex_b1.hex_ed.Def_GroundTheory_FunctionField_PlaceBridge
import Definitions.hex_07.hex_f5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_KaehlerPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField KaehlerDifferential IntermediateField
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable [IsFunctionField k K]
variable [PerfectField k]

theorem GroundTheory.Arith.SchemeCoh.kaehlerCoeff_D_self {t : K} (ht : D k K t ≠ 0) : kaehlerCoeff t (D k K t) = 1 := by sorry
