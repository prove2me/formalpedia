-- Prove2me | Theorems.hex_6a.hex_87.Thm_GlobalTheory_PsCo_PcdConjLow_mat_core
-- name    : GlobalTheory.PsCo.PcdConjLow.mat_core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T06:41:28.266256+00:00
-- url     : https://prove2.me/theorems/6a87083b-2613-554c-a9f9-e01f89314a67
-- title:
--   Pcd Conj Low: mat core
-- statement:
--   The Pcd Conj Low construction uses the mat core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L72-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTransposeSignFormDiagEqSignedSumCol.lean#L72-L165

import Definitions.hex_91.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RangeShape
import Mathlib
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_45.hex_c2.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_KoszulLowersPower
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_af.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTransposeSignFormDiagEqSignedSumCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.REAL (UJ KG toM)
open GlobalTheory.PsCo.Pc1 (rM Mode)
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcdConjLow
open Matrix
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.PsCo.PcdConjLow.mat_core (Y Yi : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (hd : Function.Injective d)
    (hYYi : Y * Yi = 1) (hy : Yᴴ * Formalism.REAL.Jm ε * Y = Formalism.REAL.Jm ε)
    (hSK : diagonal d ∈ Formalism.REAL.Kset ε) (hK : Yi * diagonal d * Y ∈ Formalism.REAL.Kset ε) :
    Y ∈ Formalism.REAL.Kset ε := by sorry
