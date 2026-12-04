-- Prove2me | Theorems.hex_91.hex_77.Thm_P2M_PositivityTheory_SiegelWeilFormula_Ald_YFA_toCols__wit_5f108b99e58e
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Ald_YFA_toCols__wit_5f108b99e58e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:04:11.808573+00:00
-- url     : https://prove2.me/theorems/9177b11d-6c4a-5838-bfb8-ada394e52b06
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Ald YFA to Cols  wit 5f108b99e58e: P2 M Positivity Theory Siegel Weil Formula Ald YFA to Cols  wit 5f108b99e58e
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Ald YFA to Cols  wit 5f108b99e58e construction uses the P2 M Positivity Theory Siegel Weil Formula Ald YFA to Cols  wit 5f108b99e58e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SigSig.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/LagrangianDecomposition/SigSig.lean#L23-L33

import Definitions.hex_5a.hex_07.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_LdExOfLeaves
import Definitions.hex_ac.hex_39.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameA
import Definitions.hex_89.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroConjNegOfCmExtensionStatement
import Definitions.hex_2e.hex_10.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LagrangianDecomposition_SigSig
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Ald PositivityTheory.SiegelWeilFormula.Ald.YFA
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_Ald_YFA_toCols__wit_5f108b99e58e {n : ℕ} (T : GL (Fin n) E) (a : E) :
    ∃ t : GL (Fin n) E, (GlobalTheory.ThK.Dbl.Frame.two 1 * GlobalTheory.ThK.Dbl.Frame.wit a T).1.toCols₁ = diagCols (Fin n) * t.1 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Ald».«YFA».«toCols₁_wit» := P2M_PositivityTheory_SiegelWeilFormula_Ald_YFA_toCols__wit_5f108b99e58e
