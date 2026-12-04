-- Prove2me | Theorems.hex_a4.hex_6a.Thm_P2M_PositivityTheory_SiegelWeilFormula_Afc_map__mul__45120b7e2ed3
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Afc_map__mul__45120b7e2ed3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:23:28.952929+00:00
-- url     : https://prove2.me/theorems/a46a8a95-9eb1-5c32-bfaf-1524e3cd4c72
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Afc map  mul  45120b7e2ed3: P2 M Positivity Theory Siegel Weil Formula Afc map  mul  45120b7e2ed3
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Afc map  mul  45120b7e2ed3 construction uses the P2 M Positivity Theory Siegel Weil Formula Afc map  mul  45120b7e2ed3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/CongUnip.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicFormCongruences/CongUnip.lean#L101-L103

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_59.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_ExistsGlCol
import Definitions.hex_a4.hex_eb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_IncMFromBlocks
import Definitions.hex_75.hex_94.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_CongUnip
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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField E]

theorem P2M_PositivityTheory_SiegelWeilFormula_Afc_map__mul__45120b7e2ed3 {p q r : Type} [Fintype q] (X : Matrix p q E) (Z : Matrix q r E) :
    (X * Z).map σ = X.map σ * Z.map σ := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Afc».«mapσ_mul'» := P2M_PositivityTheory_SiegelWeilFormula_Afc_map__mul__45120b7e2ed3
