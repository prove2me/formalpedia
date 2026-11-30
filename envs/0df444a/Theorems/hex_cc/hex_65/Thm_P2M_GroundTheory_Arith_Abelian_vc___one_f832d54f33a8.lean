-- Prove2me | Theorems.hex_cc.hex_65.Thm_P2M_GroundTheory_Arith_Abelian_vc___one_f832d54f33a8
-- name    : P2M_GroundTheory_Arith_Abelian_vc___one_f832d54f33a8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:47:48.911674+00:00
-- url     : https://prove2.me/theorems/cc65ce09-4ab8-5935-8398-768c81382a6e
-- title:
--   P2 M Ground Theory Arith Abelian vc   one f832d54f33a8: P2 M Ground Theory Arith Abelian vc   one f832d54f33a8
-- statement:
--   The P2 M Ground Theory Arith Abelian vc   one f832d54f33a8 construction uses the P2 M Ground Theory Arith Abelian vc   one f832d54f33a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L399-L400
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronIstar.lean#L399-L400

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
omit [IsFractionRing 𝒪 K] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [(W.map (algebraMap 𝒪 K)).IsElliptic] hπ

theorem P2M_GroundTheory_Arith_Abelian_vc___one_f832d54f33a8 (r s t : 𝒪) : ((⟨1, r, s, t⟩ : VariableChange 𝒪) • W).Δ = W.Δ := by sorry

alias «GroundTheory».«Arith».«Abelian».«vc_Δ_one» := P2M_GroundTheory_Arith_Abelian_vc___one_f832d54f33a8
