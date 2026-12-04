-- Prove2me | Theorems.hex_81.hex_f9.Thm_GroundTheory_Global_invDeriv_genY
-- name    : GroundTheory.Global.invDeriv_genY
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:16:53.182602+00:00
-- url     : https://prove2.me/theorems/81f92afb-7bbe-59a4-9582-d9e7d1e7f36c
-- title:
--   Global: inv Deriv gen Y
-- statement:
--   The Global construction uses the inv Deriv gen Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionDifferential.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionDifferential.lean#L41-L44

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

theorem GroundTheory.Global.invDeriv_genY : invDeriv E (genY E) = 3 * genX E ^ 2 +
    2 * algebraMap F _ E.a₂ * genX E + algebraMap F _ E.a₄ - algebraMap F _ E.a₁ * genY E := by sorry
