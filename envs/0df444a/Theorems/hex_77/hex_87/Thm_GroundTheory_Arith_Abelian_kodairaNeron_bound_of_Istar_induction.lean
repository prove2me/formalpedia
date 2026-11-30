-- Prove2me | Theorems.hex_77.hex_87.Thm_GroundTheory_Arith_Abelian_kodairaNeron_bound_of_Istar_induction
-- name    : GroundTheory.Arith.Abelian.kodairaNeron_bound_of_Istar_induction
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:47:46.018529+00:00
-- url     : https://prove2.me/theorems/7787094b-323f-5e9d-95f1-78bbe13e33d7
-- title:
--   Abelian: kodaira Neron bound of Istar induction
-- statement:
--   The Abelian construction uses the kodaira Neron bound of Istar induction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L413-L449
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L413-L449

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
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
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
local notation "ι" => algebraMap 𝒪 K

theorem GroundTheory.Arith.Abelian.kodairaNeron_bound_of_Istar_induction (N : ℕ) : ∀ (d j : ℕ) (W' : WeierstrassCurve 𝒪)
    [(W'.map (algebraMap 𝒪 K)).IsElliptic], 2 ≤ j → j + d = N → ¬π ^ N ∣ W'.Δ →
      StageY π j W' → KNBound K W' 4 := by sorry
