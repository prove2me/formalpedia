-- Prove2me | Theorems.hex_5c.hex_26.Thm_PositivityTheory_SiegelWeilFormula_Aeis_isGrowForm_evAt
-- name    : PositivityTheory.SiegelWeilFormula.Aeis.isGrowForm_evAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:41:51.87149+00:00
-- url     : https://prove2.me/theorems/5c266de2-83f1-5828-bd4c-aaf807c46e63
-- title:
--   Aeis: is Grow Form ev At
-- statement:
--   The Aeis construction uses the is Grow Form ev At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicEisensteinSeries/IsGrowFormEvAt.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AdelicEisensteinSeries/IsGrowFormEvAt.lean#L26-L30

import Definitions.hex_a1.hex_93.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicEisensteinSeries_EisHalfPlaneW
import Definitions.hex_24.hex_0d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicEisensteinSeries_SiegelMultW
import Definitions.hex_b1.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicEisensteinSeries_IsGrowFormEvAt
import Theorems.hex_cd.hex_ad.Thm_SiegelEisensteinSeries_BRoad_isGrowForm_evAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Aeis

theorem PositivityTheory.SiegelWeilFormula.Aeis.isGrowForm_evAt {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n : ℕ} {Y : Spc F E n} (x : G2 σ Y) : IsGrowForm (evAt x) := by sorry
