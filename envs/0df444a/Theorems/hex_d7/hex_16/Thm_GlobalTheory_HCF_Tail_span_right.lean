-- Prove2me | Theorems.hex_d7.hex_16.Thm_GlobalTheory_HCF_Tail_span_right
-- name    : GlobalTheory.HCF.Tail.span_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T21:00:44.409179+00:00
-- url     : https://prove2.me/theorems/d716a28c-9675-58da-890a-c5bdb173ae60
-- title:
--   Tail: span right
-- statement:
--   The Tail construction uses the span right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormsUniformlySmallOutsideCompactBand.lean#L95-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspFormsUniformlySmallOutsideCompactBand.lean#L95-L97

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_58.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFormsEquicontinuousOnBandStatement
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsCompactDetBandSiegelSetStatement
import Definitions.hex_7c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjFiniteUnipotentMemOpenSubgroupStatement
import Definitions.hex_e7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjArchUnipotentMemNhdsOneStatement
import Definitions.hex_07.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalNormLeOfOscillationScaledUnipFDStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsUniformlySmallOutsideCompactBand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.HCF GlobalTheory.HCF.Tail
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} {L : Subgroup (GL (Fin a) (Af E))}
  {W : Submodule ℂ (Kinf E a → ℂ)} {X : Set (Module.End ℂ (Sm E a) → ℂ)} {N : ℕ}

theorem GlobalTheory.HCF.Tail.span_right {φ : Sm E a} (hφ : φ ∈ Submodule.span ℂ (formsGL E a L W X N)) {l : GL (Fin a) (Af E)} (hl : l ∈ L)
    (g : GA E a) : φ.1 (g * finGL E a l) = φ.1 g := by sorry
