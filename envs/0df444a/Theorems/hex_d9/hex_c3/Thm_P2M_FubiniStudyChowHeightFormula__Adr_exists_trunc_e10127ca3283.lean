-- Prove2me | Theorems.hex_d9.hex_c3.Thm_P2M_FubiniStudyChowHeightFormula__Adr_exists_trunc_e10127ca3283
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_exists_trunc_e10127ca3283
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:10.564136+00:00
-- url     : https://prove2.me/theorems/d9c31f3f-5381-5c0a-89db-a4d5248ecd67
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr exists trunc e10127ca3283: P2 M Fubini Study Chow Height Formula  Adr exists trunc e10127ca3283
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr exists trunc e10127ca3283 construction uses the P2 M Fubini Study Chow Height Formula  Adr exists trunc e10127ca3283 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsAdjOne.lean#L73-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ExistsAdjOne.lean#L73-L91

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

theorem P2M_FubiniStudyChowHeightFormula__Adr_exists_trunc_e10127ca3283 (S : Thick (dp0 R) s) (hS : InN κ S) (n : ℕ) (hn : 1 ≤ n) :
    ∃ (P : Thick (dp0 R) s) (i : S ⟶ P), InN κ P ∧ IsLev P.δ n ∧
      ∀ (V : Thick (dp0 R) s), IsLev V.δ n → ∀ (φ : S ⟶ V), ∃! ψ : P ⟶ V, i ≫ ψ = φ := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«exists_trunc» := P2M_FubiniStudyChowHeightFormula__Adr_exists_trunc_e10127ca3283
