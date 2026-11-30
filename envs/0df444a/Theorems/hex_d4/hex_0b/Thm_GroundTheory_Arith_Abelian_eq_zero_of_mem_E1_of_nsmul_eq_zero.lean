-- Prove2me | Theorems.hex_d4.hex_0b.Thm_GroundTheory_Arith_Abelian_eq_zero_of_mem_E1_of_nsmul_eq_zero
-- name    : GroundTheory.Arith.Abelian.eq_zero_of_mem_E1_of_nsmul_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:48:29.677739+00:00
-- url     : https://prove2.me/theorems/d40b8f29-7dca-5010-a9ab-af9bc7d09a32
-- title:
--   Abelian: eq zero of mem E1 of nsmul eq zero
-- statement:
--   The Abelian construction uses the eq zero of mem E1 of nsmul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/FormalGroupTorsion.lean#L97-L102

import Mathlib
import Definitions.hex_88.hex_c9.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupFiltration
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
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
open IsLocalRing GroundTheory.LocalField.FormalGroup
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  [(W.map (algebraMap 𝒪 K)).IsElliptic] [DecidableEq K]

theorem GroundTheory.Arith.Abelian.eq_zero_of_mem_E1_of_nsmul_eq_zero {n : ℕ} (hn : IsUnit (n : 𝒪))
    {P : (W.map (algebraMap 𝒪 K)).toAffine.Point} (hP : P ∈ E1 K W) (hnP : n • P = 0) : P = 0 := by sorry
