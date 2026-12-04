-- Prove2me | Theorems.hex_63.hex_73.Thm_P2M_GlobalTheory_TypeAsm_FibCard_stab_of_fix__ba734bca24ac
-- name    : P2M_GlobalTheory_TypeAsm_FibCard_stab_of_fix__ba734bca24ac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:36.459316+00:00
-- url     : https://prove2.me/theorems/637373f2-7d83-50a8-be3e-b06d50b9f67f
-- title:
--   P2 M Global Theory Type Asm Fib Card stab of fix  ba734bca24ac: P2 M Global Theory Type Asm Fib Card stab of fix  ba734bca24ac
-- statement:
--   The P2 M Global Theory Type Asm Fib Card stab of fix  ba734bca24ac construction uses the P2 M Global Theory Type Asm Fib Card stab of fix  ba734bca24ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameClassTermCountLeCardAut.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameClassTermCountLeCardAut.lean#L18-L33

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_62.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EqCHolds
import Definitions.hex_c2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProofStatement
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_9a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameClassTermCountLeCardAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.FibCard
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem P2M_GlobalTheory_TypeAsm_FibCard_stab_of_fix__ba734bca24ac (u : D.what₂.Word) {a : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hi : a ∈ Formalism.HermitianLatticesTheory.isom (VS D).hT)
    (hfix : ∀ c, a ((F0 X u).e c) = (F0 X u).e c) : a ∈ stabF D (X.Fu u) := by sorry

alias «GlobalTheory».«TypeAsm».«FibCard».«stab_of_fix'» := P2M_GlobalTheory_TypeAsm_FibCard_stab_of_fix__ba734bca24ac
