-- Prove2me | Theorems.hex_5f.hex_83.Thm_PositivityTheory_SiegelWeilFormula_kunf_unfold
-- name    : PositivityTheory.SiegelWeilFormula.kunf.unfold
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:35:48.837434+00:00
-- url     : https://prove2.me/theorems/5f839a4e-3049-5b26-b073-0acb2b13cf98
-- title:
--   kunf: unfold
-- statement:
--   The kunf construction uses the unfold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/UnfoldOf.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnfoldingCompactness/UnfoldOf.lean#L12-L30

import Definitions.hex_de.hex_03.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_UnfoldCore
import Definitions.hex_f9.hex_18.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IsClosedSiegelStabiliser
import Definitions.hex_64.hex_b9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_UnfoldOf
import Theorems.hex_db.hex_fd.Thm_GlobalTheory_ThK_Dbl_An_unfold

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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kunf

theorem PositivityTheory.SiegelWeilFormula.kunf.unfold : Unfold := by sorry
