-- Prove2me | Theorems.hex_57.hex_59.Thm_GlobalTheory_T_phi_invariance_ramified_place_sharp
-- name    : GlobalTheory.T.phi_invariance_ramified_place_sharp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:39:58.346261+00:00
-- url     : https://prove2.me/theorems/5759b613-d2d6-5782-9186-f3e1dc75d5af
-- title:
--   T: phi invariance ramified place sharp
-- statement:
--   The T construction uses the phi invariance ramified place sharp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiInvarianceRamifiedPlaceSharp.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PhiInvarianceRamifiedPlaceSharp.lean#L5-L6

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_fe.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceRamifiedPlaceSharp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col NumberField IsDedekindDomain Classical

theorem GlobalTheory.T.phi_invariance_ramified_place_sharp : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) (sharp : Bool) (i : ℕ) (P : rowSG Pr sel mu), i + 2 ≤ R.m → (qOf P.1).Prime → ((qOf P.1 : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal ^ 2 → P.1 ∈ Pr.vGs → sharp = true → ∀ κ ∈ Jat (Pr := Pr) (R := R) sharp (i + 1) P.1, ∀ x, PhiAt Ch mu sharp i P.1 (κ.toLinearMap ∘ₗ x) * muAt Ch sel mu cst i P ((LinearEquiv.det κ : X.Eˣ) : X.E) = lamRow Ch mu sharp (i + 1) P.1 κ.toLinearMap * PhiAt Ch mu sharp i P.1 x := by sorry
