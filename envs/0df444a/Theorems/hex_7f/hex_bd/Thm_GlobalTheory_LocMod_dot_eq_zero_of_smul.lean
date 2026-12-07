-- Prove2me | Theorems.hex_7f.hex_bd.Thm_GlobalTheory_LocMod_dot_eq_zero_of_smul
-- name    : GlobalTheory.LocMod.dot_eq_zero_of_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:55:04.499522+00:00
-- url     : https://prove2.me/theorems/7fbdd420-e7c5-596b-82b8-3ccc0e916408
-- title:
--   Loc Mod: dot eq zero of smul
-- statement:
--   The Loc Mod construction uses the dot eq zero of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselFourierJacobiNormalFramesExistSplitPlace.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BesselFourierJacobiNormalFramesExistSplitPlace.lean#L63-L67

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiNormalFramesExistSplitPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod

theorem GlobalTheory.LocMod.dot_eq_zero_of_smul {k : Type} [Field k] {N : ℕ} {v w : Fin N → k} {c : k} (hc : c ≠ 0)
    (h : v ⬝ᵥ (fun r => c * w r) = 0) : v ⬝ᵥ w = 0 := by sorry
