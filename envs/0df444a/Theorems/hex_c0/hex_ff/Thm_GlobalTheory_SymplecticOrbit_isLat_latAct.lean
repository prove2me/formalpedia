-- Prove2me | Theorems.hex_c0.hex_ff.Thm_GlobalTheory_SymplecticOrbit_isLat_latAct
-- name    : GlobalTheory.SymplecticOrbit.isLat_latAct
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:11:22.167094+00:00
-- url     : https://prove2.me/theorems/c0ff2358-cf66-4620-a027-3e41c6b3fc33
-- title:
--   Symplectic Orbit: is Lat lat Act
-- statement:
--   The Symplectic Orbit construction uses the is Lat lat Act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L185-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L185-L200

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}

theorem GlobalTheory.SymplecticOrbit.isLat_latAct (γ : Sp g) {M : Submodule ℤ (Fl g)} (hM : IsLat M) : IsLat (latAct M γ) := by sorry
