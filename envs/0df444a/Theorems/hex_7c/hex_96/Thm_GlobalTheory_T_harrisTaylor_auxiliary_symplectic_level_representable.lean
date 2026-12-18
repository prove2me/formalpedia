-- Prove2me | Theorems.hex_7c.hex_96.Thm_GlobalTheory_T_harrisTaylor_auxiliary_symplectic_level_representable
-- name    : GlobalTheory.T.harrisTaylor_auxiliary_symplectic_level_representable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T07:05:54.748706+00:00
-- url     : https://prove2.me/theorems/7c96e203-74e7-5839-a6f2-ca6fff35a824
-- title:
--   T: harris Taylor auxiliary symplectic level representable
-- statement:
--   The T construction uses the harris Taylor auxiliary symplectic level representable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorAuxiliarySymplecticLevelRepresentablStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorAuxiliarySymplecticLevelRepresentablStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorAuxiliarySymplecticLevelRepresentabl
import Definitions.hex_97.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeFinrankLa
import Definitions.hex_65.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorAuxiliarySymplecticLevelRepresentablStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.harrisTaylor_auxiliary_symplectic_level_representable : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] [IsNoetherianRing R] (b : Base D R) (N M e : ℕ), 3 ≤ N → N.Coprime p → 3 ≤ M → Odd M → M.Coprime p → e.Coprime p → M.Coprime e → (∀ f : D.La →ₗ[ℤ] ℤ, ∃ x, D.EF x = e • f) → SDRep (Module.finrank ℤ D.La / 2) M e → HasLevelStructureOfLevel b N (Module.finrank ℤ D.La / 2) M := by sorry
