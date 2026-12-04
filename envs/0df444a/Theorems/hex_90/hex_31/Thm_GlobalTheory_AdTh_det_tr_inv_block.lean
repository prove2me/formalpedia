-- Prove2me | Theorems.hex_90.hex_31.Thm_GlobalTheory_AdTh_det_tr_inv_block
-- name    : GlobalTheory.AdTh.det_tr_inv_block
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:45:53.545152+00:00
-- url     : https://prove2.me/theorems/9031924f-b479-5ddc-8f68-0eff7867fa2b
-- title:
--   Ad Th: det tr inv block
-- statement:
--   The Ad Th construction uses the det tr inv block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetOfIsONFr.lean#L47-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetOfIsONFr.lean#L47-L88

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_3d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsONFr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdTh
noncomputable section

theorem GlobalTheory.AdTh.det_tr_inv_block {r : ℕ} (P Q b : Matrix (Fin r) (Fin r) ℂ) (hb : IsUnit b.det) (hPQ : P + Q = 1)
    (hPP : P * P = P) (hc : b * P = P * b) (hs : Pᵀ = P) :
    (P * bᵀ + Q * b⁻¹).det ≠ 0 ∧ (P * bᵀ + Q * b⁻¹).det = (P * b + Q).det / (Q * b + P).det := by sorry
