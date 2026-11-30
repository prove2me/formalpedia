-- Prove2me | Theorems.hex_a5.hex_be.Thm_GroundTheory_Arith_Abelian_E1_le_E0
-- name    : GroundTheory.Arith.Abelian.E1_le_E0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:49:50.500845+00:00
-- url     : https://prove2.me/theorems/a5be0af8-2d08-511f-a888-2400fdefe6fa
-- title:
--   Abelian: E1 le E0
-- statement:
--   The Abelian construction uses the E1 le E0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupReduction.lean#L766-L769
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupReduction.lean#L766-L769

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_af.hex_ad.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
variable (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [(W.map (algebraMap 𝒪 K)).IsElliptic]
variable [DecidableEq K] [DecidableEq (ResidueField 𝒪)]

theorem GroundTheory.Arith.Abelian.E1_le_E0 : E1 K W ≤ E0 K W := by sorry
