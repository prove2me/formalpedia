-- Prove2me | Theorems.hex_a4.hex_cc.Thm_GlobalTheory_CongTop_Swap_mem_lamAf_iff
-- name    : GlobalTheory.CongTop.Swap.mem_lamAf_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:48:24.511376+00:00
-- url     : https://prove2.me/theorems/a4cc81e3-2165-544c-b00f-84be20ff98a8
-- title:
--   Swap: mem lam Af iff
-- statement:
--   The Swap construction uses the mem lam Af iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousMulEquivCongruenceTopologyAdelic.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsContinuousMulEquivCongruenceTopologyAdelic.lean#L37-L51

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemAdelicLatticeClosureIffSwapMemSpan
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_e3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousMulEquivCongruenceTopologyAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S Formalism.BasicNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Classical
open GlobalTheory GlobalTheory.CongTop GlobalTheory.CongTop.Swap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (topTens)
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology

theorem GlobalTheory.CongTop.Swap.mem_lamAf_iff {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (L : Submodule (𝓞 E) (Fin n → E)) (y : Fin n → E ⊗[F] Af F) :
    y ∈ lamAf (F := F) L ↔ (fun i => Algebra.TensorProduct.comm F E (Af F) (y i)) ∈
      Formalism.MainNotions.StandardLattice.latHat F E (L : Set (Fin n → E)) := by sorry
