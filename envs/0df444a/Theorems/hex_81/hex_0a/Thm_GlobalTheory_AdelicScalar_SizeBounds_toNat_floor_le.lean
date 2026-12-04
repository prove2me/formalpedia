-- Prove2me | Theorems.hex_81.hex_0a.Thm_GlobalTheory_AdelicScalar_SizeBounds_toNat_floor_le
-- name    : GlobalTheory.AdelicScalar.SizeBounds.toNat_floor_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:45:39.061135+00:00
-- url     : https://prove2.me/theorems/810acfef-9a07-5e3b-8f2a-a68d352c1fb3
-- title:
--   Size Bounds: to Nat floor le
-- statement:
--   The Size Bounds construction uses the to Nat floor le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToNatFloorLe.lean#L54-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToNatFloorLe.lean#L54-L62

import Mathlib
import Definitions.hex_9f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerProductFormula
import Definitions.hex_37.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToNatFloorLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdelicScalar GlobalTheory.AdelicScalar.SizeBounds

theorem GlobalTheory.AdelicScalar.SizeBounds.toNat_floor_le (x : ℚ) (c : ℝ) (hc : 0 ≤ c) (hx : (x : ℝ) ≤ c) : ((⌊x⌋.toNat : ℕ) : ℝ) ≤ c := by sorry
