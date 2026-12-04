-- Prove2me | Theorems.hex_93.hex_3d.Thm_PositivityTheory_SiegelWeilFormula_Afc_blk_form_one
-- name    : PositivityTheory.SiegelWeilFormula.Afc.blk_form_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:58:48.846047+00:00
-- url     : https://prove2.me/theorems/933d79d9-af43-5274-a9a9-0bcdd5fb2e3a
-- title:
--   Afc: blk form one
-- statement:
--   The Afc construction uses the blk form one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/IncMFromBlocks.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/IncMFromBlocks.lean#L58-L61

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_IncMFromBlocks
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
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw SiegelEisensteinSeries.Grp PositivityTheory.SiegelWeilFormula.kfour
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n}

theorem PositivityTheory.SiegelWeilFormula.Afc.blk_form_one {ε : ℤˣ} {A D : Matrix (Fin n) (Fin n) (AE F E)} (h1 : Aᵀ * D.map (cA σ) = 1)
    (h2 : Dᵀ * A.map (cA σ) = 1) :
    (Matrix.fromBlocks A 0 0 D)ᵀ * QA (F := F) (E := E) n ε * (Matrix.fromBlocks A 0 0 D).map (cA σ) = QA n ε := by sorry
