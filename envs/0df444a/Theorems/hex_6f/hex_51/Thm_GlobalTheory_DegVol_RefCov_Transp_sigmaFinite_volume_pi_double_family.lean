-- Prove2me | Theorems.hex_6f.hex_51.Thm_GlobalTheory_DegVol_RefCov_Transp_sigmaFinite_volume_pi_double_family
-- name    : GlobalTheory.DegVol.RefCov.Transp.sigmaFinite_volume_pi_double_family
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:46:49.435271+00:00
-- url     : https://prove2.me/theorems/6f51c68f-a6f7-5da3-a77b-4ab19dcc22d4
-- title:
--   Transp: sigma Finite volume pi double family
-- statement:
--   The Transp construction uses the sigma Finite volume pi double family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingCommonStabilizerCoordinatesAtPl.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingCommonStabilizerCoordinatesAtPl.lean#L64-L68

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

theorem GlobalTheory.DegVol.RefCov.Transp.sigmaFinite_volume_pi_double_family (I J A : Type) [Fintype I] [Fintype J] [MeasureSpace A] [SigmaFinite (volume : Measure A)] :
    SigmaFinite (volume : Measure (I → J → A)) := by sorry
