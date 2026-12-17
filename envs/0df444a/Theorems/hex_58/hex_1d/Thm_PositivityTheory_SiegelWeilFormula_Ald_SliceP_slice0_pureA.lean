-- Prove2me | Theorems.hex_58.hex_1d.Thm_PositivityTheory_SiegelWeilFormula_Ald_SliceP_slice0_pureA
-- name    : PositivityTheory.SiegelWeilFormula.Ald.SliceP.slice0_pureA
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T21:45:14.449099+00:00
-- url     : https://prove2.me/theorems/581d5216-e5c9-57bf-b2ed-c88b13f8eac7
-- title:
--   Slice P: slice0 pure A
-- statement:
--   The Slice P construction uses the slice0 pure A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ExistsSchwartzOneCpt.lean#L63-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/ExistsSchwartzOneCpt.lean#L63-L74

import Definitions.hex_ba.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SliceFacts
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_09.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZero
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_de.hex_20.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_ExistsSchwartzOneCpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald
open PositivityTheory.SiegelWeilFormula.Ald.SliceP
variable {F : Type} [Field F] [NumberField F]

theorem PositivityTheory.SiegelWeilFormula.Ald.SliceP.slice0_pureA {κ' κ'' : Type} [Fintype κ'] [Fintype κ''] (f : SchwartzMap (κ' ⊕ κ'' → mixedEmbedding.mixedSpace F) ℂ)
    (g : (κ' ⊕ κ'' → Af F) → ℂ) :
    slice0 κ' κ'' (pureA F f g) = pureA F (sliceCLM _ κ' κ'' f) (fun x => g (Sum.elim x 0)) := by sorry
