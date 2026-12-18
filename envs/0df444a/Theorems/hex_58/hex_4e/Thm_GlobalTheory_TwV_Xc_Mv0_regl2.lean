-- Prove2me | Theorems.hex_58.hex_4e.Thm_GlobalTheory_TwV_Xc_Mv0_regl2
-- name    : GlobalTheory.TwV.Xc.Mv0.regl2
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T22:45:18.442616+00:00
-- url     : https://prove2.me/theorems/584e07c8-14c8-5a63-9bba-7e5bff341c98
-- title:
--   Mv0: regl2
-- statement:
--   The Mv0 construction uses the regl2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepZeroLatticeTupleMoveByRationalIsometry.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/StepZeroLatticeTupleMoveByRationalIsometry.lean#L68-L73

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_fb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPtMoveEq
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ReindexRenamePointDetLatK
import Definitions.hex_b5.hex_b0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
import Definitions.hex_66.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepZeroLatticeTupleMoveByRationalIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.Mv0
open Formalism.MainNotions.G.CmpJ.PStabEq

theorem GlobalTheory.TwV.Xc.Mv0.regl2 {R : Type} [CommRing R] {a N : ℕ} (h : a = N) (h' : N = a) (y : GL (Fin N) R) :
    Formalism.L2.PairingIndexBounds.F.reGL (finCongr h) (Formalism.L2.PairingIndexBounds.F.reGL (finCongr h') y) = y := by sorry
