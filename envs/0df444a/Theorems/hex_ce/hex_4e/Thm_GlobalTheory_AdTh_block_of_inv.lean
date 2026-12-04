-- Prove2me | Theorems.hex_ce.hex_4e.Thm_GlobalTheory_AdTh_block_of_inv
-- name    : GlobalTheory.AdTh.block_of_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:45:18.79415+00:00
-- url     : https://prove2.me/theorems/ce4ead3b-4298-526f-b205-b1442c01ba14
-- title:
--   Ad Th: block of inv
-- statement:
--   The Ad Th construction uses the block of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetOfIsONFr.lean#L151-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitDetOfIsONFr.lean#L151-L181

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

theorem GlobalTheory.AdTh.block_of_inv {r : ℕ} (P x k s : Matrix (Fin r) (Fin r) ℂ) (hx : IsUnit x.det)
    (h1 : s * x = -(x * ((2 : ℂ) • P - 1))) (h2 : s * (k * x) = -(k * x * ((2 : ℂ) • P - 1))) :
    (x⁻¹ * (k * x)) * P = P * (x⁻¹ * (k * x)) ∧
      ((1 / 2 : ℂ) • (1 - s) * k + (1 / 2 : ℂ) • (1 + s)).det = (P * (x⁻¹ * (k * x)) + (1 - P)).det ∧
      ((1 / 2 : ℂ) • (1 + s) * k + (1 / 2 : ℂ) • (1 - s)).det = ((1 - P) * (x⁻¹ * (k * x)) + P).det := by sorry
