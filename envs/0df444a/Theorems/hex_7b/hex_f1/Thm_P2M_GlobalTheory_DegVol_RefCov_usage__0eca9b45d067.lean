-- Prove2me | Theorems.hex_7b.hex_f1.Thm_P2M_GlobalTheory_DegVol_RefCov_usage__0eca9b45d067
-- name    : P2M_GlobalTheory_DegVol_RefCov_usage__0eca9b45d067
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:19:28.537189+00:00
-- url     : https://prove2.me/theorems/7bf1b263-9e14-5009-93ce-526c34d820a6
-- title:
--   P2 M Global Theory Deg Vol Ref Cov usage  0eca9b45d067: P2 M Global Theory Deg Vol Ref Cov usage  0eca9b45d067
-- statement:
--   The P2 M Global Theory Deg Vol Ref Cov usage  0eca9b45d067 construction uses the P2 M Global Theory Deg Vol Ref Cov usage  0eca9b45d067 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AtPBijective.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AtPBijective.lean#L24-L27

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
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
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.RefCov

theorem P2M_GlobalTheory_DegVol_RefCov_usage__0eca9b45d067 {ι : Type} {k r j : ℕ} {β : Fin r → ℕ} :
    Function.Bijective (atP : Crd ι k r j β → ι → (UTin β → ℂ) × PTop k r j) := by sorry

alias «GlobalTheory».«DegVol».«RefCov».«usage₂» := P2M_GlobalTheory_DegVol_RefCov_usage__0eca9b45d067
