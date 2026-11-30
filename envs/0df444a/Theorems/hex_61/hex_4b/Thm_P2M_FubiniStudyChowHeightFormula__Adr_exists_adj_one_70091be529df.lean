-- Prove2me | Theorems.hex_61.hex_4b.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_adj_one_70091be529df
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_exists_adj_one_70091be529df
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:04.596395+00:00
-- url     : https://prove2.me/theorems/614bed4c-7e0a-5b0f-9e1e-d6788ecff22f
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr exists adj one 70091be529df: P2 M Fubini Study Chow Height Formula  Adr exists adj one 70091be529df
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr exists adj one 70091be529df construction uses the P2 M Fubini Study Chow Height Formula  Adr exists adj one 70091be529df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsAdjOne.lean#L93-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsAdjOne.lean#L93-L115

import Mathlib
import Definitions.hex_4b.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompF
import Definitions.hex_6e.hex_12.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_RingTrunc
import Definitions.hex_73.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsAdjOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}} {κ : DividedPowers I} {s : X ⟶ Sp R}

theorem P2M_FubiniStudyChowHeightFormula__Adr_exists_adj_one_70091be529df (S : Thick (dp0 R) s) (hS : InN κ S) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (P : Thick (dp0 R) s) (i : S ⟶ P) (y : P.B), InN κ P ∧ IsLev P.δ n ∧ y ∈ P.J ∧
      ∀ (V : Thick (dp0 R) s), IsLev V.δ n → ∀ (φ : S ⟶ V) (z : V.B), z ∈ V.J →
        ∃! ψ : P ⟶ V, i ≫ ψ = φ ∧ ψ.φ y = z := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«exists_adj_one» := P2M_FubiniStudyChowHeightFormula__Adr_exists_adj_one_70091be529df
