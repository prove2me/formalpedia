-- Prove2me | Theorems.hex_59.hex_28.Thm_GlobalTheory_SiegSpreadCore_siegPB_spread_subring
-- name    : GlobalTheory.SiegSpreadCore.siegPB_spread_subring
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:59:24.498622+00:00
-- url     : https://prove2.me/theorems/592825a3-6557-5d3d-a554-6529a21f7b7f
-- title:
--   Sieg Spread Core: sieg PB spread subring
-- statement:
--   The Sieg Spread Core construction uses the sieg PB spread subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPullbackSpreadsToIntermediateSubring.lean#L27-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPullbackSpreadsToIntermediateSubring.lean#L27-L106

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_02.hex_54.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrincipalObjectDescendsLargeSubfield
import Definitions.hex_4f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeIsoSpreadsToSubringStatement
import Definitions.hex_2b.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackCompSpreadToSubringStatement
import Definitions.hex_c6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoSpreadStatement
import Definitions.hex_05.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLevelSectionsSpreadToSubringStatement
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPullbackSpreadsToIntermediateSubring
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.SiegSpreadCore

theorem GlobalTheory.SiegSpreadCore.siegPB_spread_subring : ∀ (g n : ℕ) (B : Type) [CommRing B] (ζ : B) (S : Type) [CommRing S] (R₀ : Subring S) (s₀ : Sp R₀ ⟶ Sp B) (d₀ : SiegPre g n ζ s₀) (Y : Scheme.{0}) (sY : Y ⟶ Sp B) (u : SiegPre g n ζ sY) (h₀ : Sp R₀ ⟶ Y) (sE : Sp S ⟶ Sp B) (e : SiegPre g n ζ sE), SiegPB e d₀ (spMap R₀.subtype) → SiegPB e u (spMap R₀.subtype ≫ h₀) → ∃ F : Finset S, ∀ (R₁ : Subring S) (hle : R₀ ≤ R₁), (F : Set S) ⊆ R₁ → ∀ (s₁ : Sp R₁ ⟶ Sp B) (d₁ : SiegPre g n ζ s₁), SiegPB d₁ d₀ (spMap (Subring.inclusion hle)) → SiegPB d₁ u (spMap (Subring.inclusion hle) ≫ h₀) := by sorry
