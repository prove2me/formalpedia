-- Prove2me | Theorems.hex_b0.hex_f7.Thm_GroundTheory_Global_mem_E0Set_of_isElliptic
-- name    : GroundTheory.Global.mem_E0Set_of_isElliptic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:15:25.370605+00:00
-- url     : https://prove2.me/theorems/b0f7b05a-b38a-47dc-a50f-532a48862980
-- title:
--   Global: mem E0 Set of is Elliptic
-- statement:
--   The Global construction uses the mem E0 Set of is Elliptic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionPoints.lean#L257-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/ReductionPoints.lean#L257-L258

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

theorem GroundTheory.Global.mem_E0Set_of_isElliptic (P : (curveK K W).Point) : P ∈ E0Set K W := by sorry
