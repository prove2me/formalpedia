-- Prove2me | Theorems.hex_77.hex_f1.Thm_GlobalTheory_TwV_DelA_LastEnt_nuv_NNS
-- name    : GlobalTheory.TwV.DelA.LastEnt.nuv_NNS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:14:52.744931+00:00
-- url     : https://prove2.me/theorems/77f1ec61-680b-505d-9615-c8d6adffacad
-- title:
--   Last Ent: nuv NNS
-- statement:
--   The Last Ent construction uses the nuv NNS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RealPlaceBlockWeightLastEntryConsecutiveLevels.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RealPlaceBlockWeightLastEntryConsecutiveLevels.lean#L68-L75

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_a2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RealPlaceBlockWeightLastEntryConsecutiveLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA GlobalTheory.TwV.DelA.LastEnt
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau)

theorem GlobalTheory.TwV.DelA.LastEnt.nuv_NNS (l : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    X.nuv v (l + 1 + 1) s (NN X.G.P.m X.t (l + 1)) = -X.w v (l + 1) s + X.w v (l + 1 + 1) s := by sorry
