-- Prove2me | Theorems.hex_69.hex_9b.Thm_GroundTheory_Global_gaussResidue_gaussDeriv
-- name    : GroundTheory.Global.gaussResidue_gaussDeriv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:17:08.957548+00:00
-- url     : https://prove2.me/theorems/699b1238-39eb-55b4-9e28-f76b9a69685d
-- title:
--   Global: gauss Residue gauss Deriv
-- statement:
--   The Global construction uses the gauss Residue gauss Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionDifferential.lean#L265-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionDifferential.lean#L265-L301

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
variable {𝒪 : Type u} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type u) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [W.IsElliptic]

theorem GroundTheory.Global.gaussResidue_gaussDeriv (g : gaussRing W) :
    gaussResidue W (residue _ (gaussDeriv K W g)) =
      invDeriv (W.map (residue 𝒪)) (gaussResidue W (residue _ g)) := by sorry
