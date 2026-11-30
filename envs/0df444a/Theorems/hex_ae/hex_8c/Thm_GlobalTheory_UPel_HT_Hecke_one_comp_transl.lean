-- Prove2me | Theorems.hex_ae.hex_8c.Thm_GlobalTheory_UPel_HT_Hecke_one_comp_transl
-- name    : GlobalTheory.UPel.HT.Hecke.one_comp_transl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T22:37:39.494644+00:00
-- url     : https://prove2.me/theorems/ae8c565d-6b99-5e2e-85ed-0ae911dc6031
-- title:
--   Hecke: one comp transl
-- statement:
--   The Hecke construction uses the one comp transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompEqOneOfTransl.lean#L49-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompEqOneOfTransl.lean#L49-L51

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
variable {S : Scheme.{0}}
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R]

theorem GlobalTheory.UPel.HT.Hecke.one_comp_transl {A : Over S} [GrpObj A] (h : 𝟙_ (Over S) ⟶ A) : (1 : 𝟙_ (Over S) ⟶ A) ≫ transl h = h := by sorry
