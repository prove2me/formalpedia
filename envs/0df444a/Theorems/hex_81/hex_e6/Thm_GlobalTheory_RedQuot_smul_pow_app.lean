-- Prove2me | Theorems.hex_81.hex_e6.Thm_GlobalTheory_RedQuot_smul_pow_app
-- name    : GlobalTheory.RedQuot.smul_pow_app
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:16:55.939602+00:00
-- url     : https://prove2.me/theorems/81e66558-1ce3-5df9-b6d5-ae45cc179d6f
-- title:
--   Red Quot: smul pow app
-- statement:
--   The Red Quot construction uses the smul pow app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulPowApp.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulPowApp.lean#L28-L30

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
import Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulPowApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB mulN)
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.SerreTate
open GlobalTheory.DeRham (spOver)
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RedQuot
open WithConv Coalgebra Bialgebra

theorem GlobalTheory.RedQuot.smul_pow_app {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] (G : PDivGroup p O) (k n : ℕ) (a : G.A n) :
    Hom.app (((p : ℤ_[p]) ^ k) • 𝟙 G) n a = mulBy O (G.A n) (p ^ k) a := by sorry
