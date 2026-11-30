-- Prove2me | Theorems.hex_a8.hex_c1.Thm_GlobalTheory_FockAlg_HarmLift_minusPart_mem
-- name    : GlobalTheory.FockAlg.HarmLift.minusPart_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:21:08.572162+00:00
-- url     : https://prove2.me/theorems/a8c1be65-e9bf-5015-88d2-d30ef6d3019a
-- title:
--   Harm Lift: minus Part mem
-- statement:
--   The Harm Lift construction uses the minus Part mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFockHarmonicRepresentative.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFockHarmonicRepresentative.lean#L18-L22

import Mathlib
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_7b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLineMatrixKroneckerRightFactor
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_c4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockHarmonicRepresentative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial GlobalTheory.FockDeg
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmLift
variable {p q r s : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]

theorem GlobalTheory.FockAlg.HarmLift.minusPart_mem {Z : Mat p q} (hZ : IsPC Z) {d : ℕ} {Q : Pol p q r s}
    (hQ : Q ∈ homog (Ix p q × Ix r s) d) :
    minusPart (fockAct1 p q r s Z) Q ∈ homog (Ix p q × Ix r s) (d - 2) := by sorry
