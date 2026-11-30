-- Prove2me | Theorems.hex_c4.hex_6b.Thm_GlobalTheory_KZ_GaussDom_redA_const
-- name    : GlobalTheory.KZ.GaussDom.redA_const
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:50:38.15001+00:00
-- url     : https://prove2.me/theorems/c46b9b84-6156-4276-b9a1-254f2e396011
-- title:
--   Gauss Dom: red A const
-- statement:
--   The Gauss Dom construction uses the red A const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationSubringGaussModularFunction.lean#L149-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationSubringGaussModularFunction.lean#L149-L167

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GaussDom
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {K : Type} [Field K] [Algebra Ω K]
  (e : K →ₐ[Ω] HahnSeries ℚ Ω)

theorem GlobalTheory.KZ.GaussDom.redA_const (v : V) :
    redA V e ⟨algebraMap Ω K v, const_mem V e v v.2⟩ =
      algebraMap (IsLocalRing.ResidueField V) (HahnSeries ℚ (IsLocalRing.ResidueField V))
        (IsLocalRing.residue V v) := by sorry
