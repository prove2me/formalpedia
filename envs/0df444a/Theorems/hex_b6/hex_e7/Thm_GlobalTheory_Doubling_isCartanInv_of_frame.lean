-- Prove2me | Theorems.hex_b6.hex_e7.Thm_GlobalTheory_Doubling_isCartanInv_of_frame
-- name    : GlobalTheory.Doubling.isCartanInv_of_frame
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:14:49.40499+00:00
-- url     : https://prove2.me/theorems/b6e7a435-f2f9-51d5-95f1-683773395357
-- title:
--   Doubling: is Cartan Inv of frame
-- statement:
--   The Doubling construction uses the is Cartan Inv of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StabiliserEqCentraliserCartan.lean#L41-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StabiliserEqCentraliserCartan.lean#L41-L63

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.IndefR.Datum (IsCartanInv InfFam compAt)
open Formalism.MainNotions.StandardLattice (infMat)
variable {n : ℕ} {G b c d : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.Doubling.isCartanInv_of_frame (hbc : b * c = 1) (h : bᴴ * G * b = d) (hd : d * d = 1) (hd' : dᴴ = d) :
    IsCartanInv G (b * bᴴ * G) := by sorry
