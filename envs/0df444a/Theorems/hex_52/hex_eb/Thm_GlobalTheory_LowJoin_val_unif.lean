-- Prove2me | Theorems.hex_52.hex_eb.Thm_GlobalTheory_LowJoin_val_unif
-- name    : GlobalTheory.LowJoin.val_unif
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T08:43:36.131204+00:00
-- url     : https://prove2.me/theorems/52ebbbbd-dba7-5c05-9548-f2725a42b55d
-- title:
--   Low Join: val unif
-- statement:
--   The Low Join construction uses the val unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousOfCond.lean#L60-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ContinuousOfCond.lean#L60-L65

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeClasses
import Definitions.hex_b7.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjReferenceChartIndex
import Definitions.hex_73.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricLevelsCharactersDoubleCosetsAgreeRationStatement
import Definitions.hex_3b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistParahoricChainLastStepsAgreeColumnsStatement
import Definitions.hex_ce.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUniqueCompletionMatrixOfRationalTwistAutStatement
import Definitions.hex_6a.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FirstStepCompletionRepresentativesEqOneStatement
import Definitions.hex_4b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionRepresentativeMemPreviousIndexSetStatement
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqOfSameDoubleCosetCompletionRowRepresentativesStatement
import Definitions.hex_59.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletionRepresentativesNormalFormModUnipotentStatement
import Definitions.hex_e6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRationalDoubleCosetRepresentativeBoundsStatement
import Definitions.hex_7f.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTwistIndexRepresentativeOfBoundsStatement
import Definitions.hex_73.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousOfCond
import Theorems.hex_e3.hex_5a.Thm_GlobalTheory_CharVal_val_unif
import Theorems.hex_81.hex_3d.Thm_GlobalTheory_TwBridge_RepsOnto_val_unif

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LowJoin
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.IndefiniteRowSideFullHecke.NormalRepresentationLattice GlobalTheory.LatClass
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {s : ℕ} {X : ℕ → Type} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)] {Z : Type} [Fintype Z] [DecidableEq Z]
  {T : Chain k s X Z} {ϖ : kˣ}

theorem GlobalTheory.LowJoin.val_unif (h : GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum.IsUnif ϖ) : valuation k (ϖ : k) = uniformizer k := by sorry
