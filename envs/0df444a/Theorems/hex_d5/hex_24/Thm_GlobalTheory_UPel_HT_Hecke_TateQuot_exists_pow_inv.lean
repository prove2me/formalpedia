-- Prove2me | Theorems.hex_d5.hex_24.Thm_GlobalTheory_UPel_HT_Hecke_TateQuot_exists_pow_inv
-- name    : GlobalTheory.UPel.HT.Hecke.TateQuot.exists_pow_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:03:56.930042+00:00
-- url     : https://prove2.me/theorems/d524570e-9462-5f92-bf3e-03d69aca8068
-- title:
--   Tate Quot: exists pow inv
-- statement:
--   The Tate Quot construction uses the exists pow inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTateSimilitudeQuotientByPGroupSections.lean#L12-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTateSimilitudeQuotientByPGroupSections.lean#L12-L24

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateSimilitudeHeckeTranslateGeometric
import Definitions.hex_4d.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateSimilitudeQuotientByPGroupSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.TateQuot

theorem GlobalTheory.UPel.HT.Hecke.TateQuot.exists_pow_inv (c n : ℕ) (h : c.Coprime n) :
    ∃ u : ℕ, ∀ {G : Type} [Monoid G] (q : G), q ^ n = 1 → q ^ (c * u) = q := by sorry
