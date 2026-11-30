-- Prove2me | Theorems.hex_a4.hex_47.Thm_GlobalTheory_TorsionAbscissa_Rel_map_iff
-- name    : GlobalTheory.TorsionAbscissa.Rel.map_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:03:48.847691+00:00
-- url     : https://prove2.me/theorems/a447f4b2-d7f8-5a65-b1d7-15529044cccc
-- title:
--   Rel: map iff
-- statement:
--   The Rel construction uses the map iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionPointPadicAbscissaNormLeOne.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionPointPadicAbscissaNormLeOne.lean#L29-L34

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_69.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointPadicAbscissaNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TorsionAbscissa

theorem GlobalTheory.TorsionAbscissa.Rel.map_iff {K L : Type*} [CommRing K] [CommRing L] {f : K →+* L} (hf : Function.Injective f)
    (W : WeierstrassCurve K) (X₁ Z₁ X₂ Z₂ X₃ Z₃ X₄ Z₄ : K) :
    Rel (W.map f) (f X₁) (f Z₁) (f X₂) (f Z₂) (f X₃) (f Z₃) (f X₄) (f Z₄) ↔
      Rel W X₁ Z₁ X₂ Z₂ X₃ Z₃ X₄ Z₄ := by sorry
