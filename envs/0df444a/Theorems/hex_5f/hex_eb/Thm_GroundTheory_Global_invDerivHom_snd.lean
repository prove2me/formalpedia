-- Prove2me | Theorems.hex_5f.hex_eb.Thm_GroundTheory_Global_invDerivHom_snd
-- name    : GroundTheory.Global.invDerivHom_snd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:17:53.780263+00:00
-- url     : https://prove2.me/theorems/5feb2830-aef7-5d37-a875-c6a36143ea83
-- title:
--   Global: inv Deriv Hom snd
-- statement:
--   The Global construction uses the inv Deriv Hom snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionDifferential.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionDifferential.lean#L101-L103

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
open TrivSqZeroExt
variable {F : Type u} [Field F] (E : WeierstrassCurve F) [E.IsElliptic]

theorem GroundTheory.Global.invDerivHom_snd (f : E.toAffine.FunctionField) :
    (invDerivHom E f).snd = invDeriv E f := by sorry
