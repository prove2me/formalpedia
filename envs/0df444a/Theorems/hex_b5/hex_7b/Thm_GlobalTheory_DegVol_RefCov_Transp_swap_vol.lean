-- Prove2me | Theorems.hex_b5.hex_7b.Thm_GlobalTheory_DegVol_RefCov_Transp_swap_vol
-- name    : GlobalTheory.DegVol.RefCov.Transp.swap_vol
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:46:49.693314+00:00
-- url     : https://prove2.me/theorems/b57bbac1-9c04-5326-88a5-af54c3761dce
-- title:
--   Transp: swap vol
-- statement:
--   The Transp construction uses the swap vol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingCommonStabilizerCoordinatesAtPl.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingCommonStabilizerCoordinatesAtPl.lean#L70-L74

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_ba.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCommonStabilizerCoordinatesAtPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory.DegVol.RefCov
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RefCov GlobalTheory.DegVol.RefCov.Transp

theorem GlobalTheory.DegVol.RefCov.Transp.swap_vol (I ι A : Type) [Fintype I] [Fintype ι] [MeasureSpace A] [SigmaFinite (volume : Measure A)] :
    MeasurePreserving (fun (f : I → ι → A) (v : ι) (i : I) => f i v) volume
      (Measure.pi fun _ : ι => (volume : Measure (I → A))) := by sorry
