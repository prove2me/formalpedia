-- Prove2me | Theorems.hex_ad.hex_8b.Thm_GlobalTheory_T_stableLatticePair_projection_smul_units
-- name    : GlobalTheory.T.stableLatticePair_projection_smul_units
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T12:44:55.149046+00:00
-- url     : https://prove2.me/theorems/ad8b4d4a-1b68-5998-9be9-891f766717ed
-- title:
--   T: stable Lattice Pair projection smul units
-- statement:
--   The T construction uses the stable Lattice Pair projection smul units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StableLatticePairProjectionSmulUnitsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StableLatticePairProjectionSmulUnitsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_d0.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLatticePairProjectionSmulUnits
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComapInlMemStLat
import Definitions.hex_45.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLatticePairProjectionSmulUnitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stableLatticePair_projection_smul_units : ∀ (O E A₁ A₂ : Type) [CommRing O] [IsDomain O] [IsNoetherianRing O] [Field E] [Algebra O E] [IsFractionRing O E] [CommRing A₁] [CommRing A₂] [Algebra O A₁] [Algebra O A₂] [Algebra E A₁] [Algebra E A₂] [IsScalarTower O E A₁] [IsScalarTower O E A₂] (g₁ : A₁) (g₂ : A₂) (t : (A₁ × A₂)ˣ) (M : stLat O E ((g₁, g₂) : A₁ × A₂)), latProj O E g₁ g₂ (t • M) = t • latProj O E g₁ g₂ M := by sorry
