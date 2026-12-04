-- Prove2me | Theorems.hex_a0.hex_99.Thm_P2M_GlobalTheory_TypeAsm_FibProof_gmap_one__3fa06bdb08ac
-- name    : P2M_GlobalTheory_TypeAsm_FibProof_gmap_one__3fa06bdb08ac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:12.781329+00:00
-- url     : https://prove2.me/theorems/a099a3de-fe18-5851-9f5e-817026caef05
-- title:
--   P2 M Global Theory Type Asm Fib Proof gmap one  3fa06bdb08ac: P2 M Global Theory Type Asm Fib Proof gmap one  3fa06bdb08ac
-- statement:
--   The P2 M Global Theory Type Asm Fib Proof gmap one  3fa06bdb08ac construction uses the P2 M Global Theory Type Asm Fib Proof gmap one  3fa06bdb08ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivFramesSameSecondLatticeFiberProof.lean#L144-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EquivFramesSameSecondLatticeFiberProof.lean#L144-L145

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_17.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulMemOfOne
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_65.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHostFieldArithmeticConditionsProofStatement
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFrameSelfNormalFormExistsProofStatement
import Definitions.hex_1e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EquivFramesSameSecondLatticeFiberProof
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
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.FibProof
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D}

theorem P2M_GlobalTheory_TypeAsm_FibProof_gmap_one__3fa06bdb08ac (L : Submodule (𝓞 D.host.E) (VS D).V) : Formalism.HermitianLatticesTheory.gmap (1 : (VS D).V ≃ₗ[D.host.E] (VS D).V) L = L := by sorry

alias «GlobalTheory».«TypeAsm».«FibProof».«gmap_one'» := P2M_GlobalTheory_TypeAsm_FibProof_gmap_one__3fa06bdb08ac
