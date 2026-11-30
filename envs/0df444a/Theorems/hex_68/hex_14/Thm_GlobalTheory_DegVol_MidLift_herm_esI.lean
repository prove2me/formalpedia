-- Prove2me | Theorems.hex_68.hex_14.Thm_GlobalTheory_DegVol_MidLift_herm_esI
-- name    : GlobalTheory.DegVol.MidLift.herm_esI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:33:20.208065+00:00
-- url     : https://prove2.me/theorems/68149505-09f0-400a-a373-61f90957b18b
-- title:
--   Mid Lift: herm es I
-- statement:
--   The Mid Lift construction uses the herm es I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealisationMemStandardMiddleSpace.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealisationMemStandardMiddleSpace.lean#L22-L24

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealisationMemStandardMiddleSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory.DegVol.RefCov
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.MidLift
open GlobalTheory.DegVol.RealMat
variable {k r j : ℕ}

theorem GlobalTheory.DegVol.MidLift.herm_esI (u : Fin (2 * r + k + 1) → ℂ) (a : Fin r) :
    herm (Hpk k r) u (bvec (esI k r a)) = u (eI k r a) := by sorry
