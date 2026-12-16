-- Prove2me | Theorems.hex_d8.hex_05.Thm_GlobalTheory_T_good_reduction_model_everywhere
-- name    : GlobalTheory.T.good_reduction_model_everywhere
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:48:09.27949+00:00
-- url     : https://prove2.me/theorems/d8055149-3c89-5932-b03a-262ba190cafa
-- title:
--   T: good reduction model everywhere
-- statement:
--   The T construction uses the good reduction model everywhere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodReductionModelEverywhereStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodReductionModelEverywhereStatement.lean#L10-L11

import Mathlib
import Definitions.hex_e9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionModelEverywhere
import Mathlib
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VecMulMapEqZero
import Definitions.hex_f6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionModelEverywhereStatement
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.good_reduction_model_everywhere : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (c : Coeff l) (k : Type) [Field k] [NumberField k] (j : c.F →+* k) (o : Obj D l (baseKA l) (spMap j ≫ spMap (IntermediateField.inclusion c.le).toRingHom)), 1 ≤ D.p + D.q → (∀ p : ℕ, p.Prime → l.GoodAt p) → l.A = 1 → ∀ 𝔭 : HeightOneSpectrum (𝓞 k), HasModel o.t 𝔭 := by sorry
