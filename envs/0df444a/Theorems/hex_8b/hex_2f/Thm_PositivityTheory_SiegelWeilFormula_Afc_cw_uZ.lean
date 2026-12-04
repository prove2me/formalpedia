-- Prove2me | Theorems.hex_8b.hex_2f.Thm_PositivityTheory_SiegelWeilFormula_Afc_cw_uZ
-- name    : PositivityTheory.SiegelWeilFormula.Afc.cw_uZ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T14:12:30.787473+00:00
-- url     : https://prove2.me/theorems/8b2fe75b-e436-5af8-a452-f018b5f64409
-- title:
--   Afc: cw u Z
-- statement:
--   The Afc construction uses the cw u Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/ProjectedBlockUpperSum.lean#L332-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/ProjectedBlockUpperSum.lean#L332-L342

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_c9.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseRationalsPlusSinglePlaceAdelesStatement
import Definitions.hex_1b.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_UnipotentLeDiagonalStabiliser
import Definitions.hex_85.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_ProjectedBlockUpperSum
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (L : LD d)

theorem PositivityTheory.SiegelWeilFormula.Afc.cw_uZ (w' : InfinitePlace F) (u : Fin L.n → AE F E) :
    d.cw w' (uZ L u) = Matrix.fromBlocks (1 + d.cw w' (uN L u)) 0 0 (1 - ((d.cw w' (uN L u)).map star)ᵀ) := by sorry
