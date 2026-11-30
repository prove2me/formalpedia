-- Prove2me | Theorems.hex_8f.hex_60.Thm_GroundTheory_Arith_Abelian_notScalable_vc
-- name    : GroundTheory.Arith.Abelian.notScalable_vc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:55:04.783534+00:00
-- url     : https://prove2.me/theorems/8f600d15-69b9-4fe4-b31d-bbeb6cd763b0
-- title:
--   Abelian: not Scalable vc
-- statement:
--   The Abelian construction uses the not Scalable vc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronAdditive.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronAdditive.lean#L22-L26

import Mathlib
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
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
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
omit [IsFractionRing 𝒪 K] [DecidableEq K] [DecidableEq (ResidueField 𝒪)]
  [IsAdicComplete (maximalIdeal 𝒪) 𝒪] [(W.map (algebraMap 𝒪 K)).IsElliptic] hπ

theorem GroundTheory.Arith.Abelian.notScalable_vc {W : WeierstrassCurve 𝒪} (hmin : ∀ C : VariableChange 𝒪, ¬Scalable π (C • W))
    (C : VariableChange 𝒪) : ∀ C' : VariableChange 𝒪, ¬Scalable π (C' • C • W) := by sorry
