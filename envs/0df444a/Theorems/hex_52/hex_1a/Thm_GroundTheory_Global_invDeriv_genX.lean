-- Prove2me | Theorems.hex_52.hex_1a.Thm_GroundTheory_Global_invDeriv_genX
-- name    : GroundTheory.Global.invDeriv_genX
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:17:43.292998+00:00
-- url     : https://prove2.me/theorems/521ab63b-0160-56fa-8ed5-1da0fdeb91b3
-- title:
--   Global: inv Deriv gen X
-- statement:
--   The Global construction uses the inv Deriv gen X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionDifferential.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionDifferential.lean#L36-L39

import Mathlib
import Definitions.hex_ad.hex_cb.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDegree
import Definitions.hex_ae.hex_5c.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstantField
import Definitions.hex_44.hex_35.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDifferential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian KaehlerDifferential
open scoped Polynomial.Bivariate
universe u
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]

theorem GroundTheory.Global.invDeriv_genX : invDeriv E (genX E) = 2 * genY E +
    algebraMap F _ E.a₁ * genX E + algebraMap F _ E.a₃ := by sorry
