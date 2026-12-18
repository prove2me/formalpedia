-- Prove2me | Theorems.hex_a8.hex_1e.Thm_GlobalTheory_LieBasisChange_defect_add_smul
-- name    : GlobalTheory.LieBasisChange.defect_add_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:10:14.362598+00:00
-- url     : https://prove2.me/theorems/a81e1254-1d74-5751-86f0-f07bf84e7d9f
-- title:
--   Lie Basis Change: defect add smul
-- statement:
--   The Lie Basis Change construction uses the defect add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmTangentVectorsBasisDualLie.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiLogarithmTangentVectorsBasisDualLie.lean#L34-L39

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_69.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedQuasiLogBasisPDivGroupLieDualStatement
import Definitions.hex_11.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentOfQuasiLogarithmStatement
import Definitions.hex_bf.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupDualTangentLinearKillsIntegralStatement
import Definitions.hex_5a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmTangentVectorsBasisDualLie
import Theorems.hex_4f.hex_27.Thm_GlobalTheory_LieLin_defect_add_smul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieBasisChange
open GlobalTheory.QLog
variable {d : ℕ} {O E : Type} [CommRing O] [CommRing E] [Algebra O E]

theorem GlobalTheory.LieBasisChange.defect_add_smul {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) O}
    (hμ : ∀ i, constantCoeff (μ i) = 0) (n : ℕ) (f g : MvPowerSeries (Fin d) E) (a : O) :
    defect μ n (f + a • g) = defect μ n f + a • defect μ n g := by sorry
