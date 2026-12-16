-- Prove2me | Theorems.hex_bf.hex_46.Thm_GlobalTheory_TwV_DelA_eT_last_pair
-- name    : GlobalTheory.TwV.DelA.eT_last_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:37:49.742292+00:00
-- url     : https://prove2.me/theorems/bf46d713-26ee-58fb-9fdd-8f437aec4cd2
-- title:
--   Del A: e T last pair
-- statement:
--   The Del A construction uses the e T last pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RealPlaceBlockWeightLastEntryConsecutiveLevels.lean#L81-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RealPlaceBlockWeightLastEntryConsecutiveLevels.lean#L81-L93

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
open GlobalTheory.TwV.DelA.LastEnt

theorem GlobalTheory.TwV.DelA.eT_last_pair : ∀ {p : ℕ} [Fact p.Prime] (X : Sys p) (D : D7) (pos : (Σ v : X.Pl, Fin (X.G.P.n' v)) ≃ D.what₂.Tau) (j : ℕ) (τ : D.what₂.Tau), (eT X D pos j τ = if IsOddPos (pos.symm τ).2 then wT X D pos j τ - cT1 X D pos j τ else X.nuv (pos.symm τ).1 (j + 1) (pos.symm τ).2 (NN X.G.P.m X.t j) - wT X D pos j τ) ∧ (eT X D pos (j + 1) τ = if IsOddPos (pos.symm τ).2 then wT X D pos j τ - cT1 X D pos j τ else -wT X D pos j τ) := by sorry
