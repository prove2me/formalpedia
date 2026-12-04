-- Prove2me | Theorems.hex_62.hex_8f.Thm_GlobalTheory_Ex_ThetaDescent_exists_tateIso_of_level
-- name    : GlobalTheory.Ex.ThetaDescent.exists_tateIso_of_level
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:44:46.630944+00:00
-- url     : https://prove2.me/theorems/628fefc5-ab1d-52a4-b59d-a22ccc6c2bdc
-- title:
--   Theta Descent: exists tate Iso of level
-- statement:
--   The Theta Descent construction uses the exists tate Iso of level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTateIsoOfLevel.lean#L67-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsTateIsoOfLevel.lean#L67-L100

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_f8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTateIsoZetaEq
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_7c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTateIsoOfLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.ThetaDescent

theorem GlobalTheory.Ex.ThetaDescent.exists_tateIso_of_level {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
    (l : Geo.Tor.Level H) {k : Type} [Field k] {Q : Type} [Group Q] {act : 𝓞 E → Q → Q} {e : ℕ → Q → Q → kˣ → Prop}
    (I : TateIso D k Q act e) {N : ℕ} (hN : 0 < N)
    (he : ∀ x y c c', x ^ N = 1 → y ^ N = 1 → e N x y c → e N x y c' → c = c') (z : kˣ) (hz : IsPrimitiveRoot z N)
    (x : D.La → Q) (hadd : ∀ a b, x (a + b) = x a * x b) (hlin : ∀ (c : 𝓞 E) a, x (c • a) = act c (x a))
    (hpow : ∀ a, x a ^ N = 1) (hiso : ∀ a b, e N (x a) (x b) (z ^ D.EF a b)) :
    ∃ J : TateIso D k Q act e, J.ζ N = z ∧ ∀ a, J.ev N a = x a := by sorry
