-- Prove2me | Theorems.hex_50.hex_50.Thm_GlobalTheory_ZH_isActOf_smul_of_thC
-- name    : GlobalTheory.ZH.isActOf_smul_of_thC
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:43:56.237254+00:00
-- url     : https://prove2.me/theorems/5050b73e-3153-5d63-9460-50e35cbcc95a
-- title:
--   ZH: is Act Of smul of th C
-- statement:
--   The ZH construction uses the is Act Of smul of th C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsCombTranslatesOfNuGe.lean#L36-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsCombTranslatesOfNuGe.lean#L36-L68

import Mathlib
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_4b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationNonnegIffSpanMultiplicationTranslatesStatement
import Definitions.hex_1e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsCombTranslatesOfNuGe
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.ZH GlobalTheory.UT
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ZH

theorem GlobalTheory.ZH.isActOf_smul_of_thC (hLaw : Laws) {V : Type} [CommRing V] [IsDomain V] [CharZero V]
    (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) {F : Type} [Field F] [Algebra (FractionRing V) F]
    {ρ : LB.Gen (A.L.pull (eSec A.A))} {m : ℕ} (hm : Odd m) {th th' : SecA A F 1} {c : Γ((TFK (R := V) F).left, ⊤)}
    (eth : ∀ j, th.f j = liftFun A.A _ c * th'.f j)
    {α : LB.Gen (LB.LinComb A.L (K := Fin 2) ![(snd (TFK (R := V) F) A.A).left, (snd (TFK (R := V) F) A.A ^ m).left]
      ![((m ^ 2 : ℕ) : ℤ), -((1 : ℕ) : ℤ)])} {s₀ : SecA A F (m ^ 2)} (hα : α.IsGen)
    (hn : LB.Gen.Corr A.L _ _ _ _ (LB.pullGen A.L _ _ α (ptSecT A.A 1).left)
      (rigT A.A A.L ρ (TFK (R := V) F) (((m ^ 2 : ℕ) : ℤ) - 1)))
    (hs₀ : IsTwistPull A.A A.L (mulT A.A _ m) (snd _ A.A ^ m) (lift_snd _ _) ((m ^ 2 : ℕ) : ℤ) ((1 : ℕ) : ℤ) α th s₀)
    {x : TFK (R := V) F ⟶ A.A} (hx : x ^ (m ^ 2) = 1) {t' : SecA A F (m ^ 2)} {c' : F} (h : ThC A ρ m th' x t' c')
    {θ : ThetaGrp A.A A.L ((m ^ 2 : ℕ) : ℤ) (TFK (R := V) F)} (hθ : SymLift A.A A.L ((m ^ 2 : ℕ) : ℤ) (m ^ 2) x θ) :
    IsActOf A.A A.L ((m ^ 2 : ℕ) : ℤ) θ s₀ (SecM.toSec A.A (c • SecM.ofSec A.A t')) := by sorry
