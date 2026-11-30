-- Prove2me | Theorems.hex_77.hex_49.Thm_GroundTheory_Global_reductionHom_apply
-- name    : GroundTheory.Global.reductionHom_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:13:58.410849+00:00
-- url     : https://prove2.me/theorems/7749fa3b-ff09-5023-841c-d8aaa9ec9db2
-- title:
--   Global: reduction Hom apply
-- statement:
--   The Global construction uses the reduction Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionPoints.lean#L327-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionPoints.lean#L327-L328

import Mathlib
import Definitions.hex_af.hex_ad.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupReduction
import Definitions.hex_63.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionPoints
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
open IsLocalRing GroundTheory.Arith.Abelian
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
local notation "ρ" => residue 𝒪
variable [W.IsElliptic]
variable [DecidableEq K] [DecidableEq (ResidueField 𝒪)]

theorem GroundTheory.Global.reductionHom_apply (P : (curveK K W).Point) : reductionHom K W P = reducePoint K W P := by sorry
