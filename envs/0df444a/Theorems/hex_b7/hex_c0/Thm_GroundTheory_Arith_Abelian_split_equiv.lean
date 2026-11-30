-- Prove2me | Theorems.hex_b7.hex_c0.Thm_GroundTheory_Arith_Abelian_split_equiv
-- name    : GroundTheory.Arith.Abelian.split_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:37:56.148117+00:00
-- url     : https://prove2.me/theorems/b7c05bdc-5aa5-5c70-a8c9-2873484cb316
-- title:
--   Abelian: split equiv
-- statement:
--   The Abelian construction uses the split equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplit.lean#L193-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronSplit.lean#L193-L268

import Mathlib
import Definitions.hex_dc.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronTate
import Definitions.hex_8e.hex_62.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing IsDiscreteValuationRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
local notation "v" => addVal 𝒪

theorem GroundTheory.Arith.Abelian.split_equiv [IsMinimal 𝒪 (W.map (algebraMap 𝒪 K))]
    (hs : (W.map (algebraMap 𝒪 K)).HasSplitMultiplicativeReduction 𝒪) :
    Nonempty ((curveK K W).Point ⧸ E0 K W ≃+ ZMod (v W.Δ).toNat) := by sorry
