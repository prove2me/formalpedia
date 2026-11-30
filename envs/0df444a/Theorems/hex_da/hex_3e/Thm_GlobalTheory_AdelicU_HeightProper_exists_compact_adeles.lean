-- Prove2me | Theorems.hex_da.hex_3e.Thm_GlobalTheory_AdelicU_HeightProper_exists_compact_adeles
-- name    : GlobalTheory.AdelicU.HeightProper.exists_compact_adeles
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:39:15.746644+00:00
-- url     : https://prove2.me/theorems/da3eac90-f838-5228-9454-f3506365c22b
-- title:
--   Height Proper: exists compact adeles
-- statement:
--   The Height Proper construction uses the exists compact adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModerateGrowthOfHasCompactSupport.lean#L79-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ModerateGrowthOfHasCompactSupport.lean#L79-L102

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_d7.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemStabLocStdLatticeIffHtFinEqOne
import Definitions.hex_49.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsHeightLeTwoMulQuotHeight
import Definitions.hex_cd.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProof
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.AdelicU.HeightProper

theorem GlobalTheory.AdelicU.HeightProper.exists_compact_adeles (B : InfinitePlace F → ℝ) (c : ℝ≥0) : ∃ C : Set (AF F), IsCompact C ∧
    ∀ a : AF F, (∀ w, ‖evInf F w a‖ ≤ B w) → ∀ d : ℕ, 0 < d → (d : ℝ≥0) ≤ c →
      (∀ v, ‖(d : Fv F v) * evFin F v a‖ ≤ 1) → a ∈ C := by sorry
