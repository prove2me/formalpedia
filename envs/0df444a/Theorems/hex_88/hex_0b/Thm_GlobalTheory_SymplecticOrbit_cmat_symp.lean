-- Prove2me | Theorems.hex_88.hex_0b.Thm_GlobalTheory_SymplecticOrbit_cmat_symp
-- name    : GlobalTheory.SymplecticOrbit.cmat_symp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:27:03.250042+00:00
-- url     : https://prove2.me/theorems/880b74d0-f1b6-4d24-b1a4-3d8138c685de
-- title:
--   Symplectic Orbit: cmat symp
-- statement:
--   The Symplectic Orbit construction uses the cmat symp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSymplecticPreservesOrbits.lean#L23-L30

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

theorem GlobalTheory.SymplecticOrbit.cmat_symp (γ : Sp g) : (cmat γ)ᵀ * J (Fin g) ℂ * cmat γ = J (Fin g) ℂ := by sorry
