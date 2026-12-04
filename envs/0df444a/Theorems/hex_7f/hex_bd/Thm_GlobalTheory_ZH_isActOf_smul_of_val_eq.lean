-- Prove2me | Theorems.hex_7f.hex_bd.Thm_GlobalTheory_ZH_isActOf_smul_of_val_eq
-- name    : GlobalTheory.ZH.isActOf_smul_of_val_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:43:54.241183+00:00
-- url     : https://prove2.me/theorems/7fbd7929-2021-5bdb-8418-b876e78d533c
-- title:
--   ZH: is Act Of smul of val eq
-- statement:
--   The ZH construction uses the is Act Of smul of val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsCombTranslatesOfNuGe.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsIsCombTranslatesOfNuGe.lean#L15-L34

import Mathlib
import Definitions.hex_4e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormVal
import Definitions.hex_3e.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverMove
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_4b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationNonnegIffSpanMultiplicationTranslatesStatement
import Definitions.hex_1e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsCombTranslatesOfNuGe
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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

theorem GlobalTheory.ZH.isActOf_smul_of_val_eq {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} (hL : L.IsLB) {T : Over S}
    {m : T ⊗ A ⟶ A} {a b : ℤ} {α α' : LB.Gen (LB.LinComb L (K := Fin 2) ![(snd T A).left, m.left] ![a, -b])}
    (ea : ∀ (r : (T ⊗ A).left ⟶ (T ⊗ A).left) y J, Good L y J → val α r y J = val α' r y J)
    {θ θ' : ThetaGrp A L a T} (ept : θ.pt = θ'.pt)
    (eθ : ∀ y J, Good L y J → val θ.φ (𝟙 _) y J = val θ'.φ (𝟙 _) y J)
    {th th' : LB.Sec (LPow A L b T)} {s₀ s₁ t' : LB.Sec (LPow A L a T)} {c : Γ(T.left, ⊤)}
    (eth : ∀ j, th.f j = liftFun A _ c * th'.f j)
    (hs₀ : IsTwistPull A L (lift (fst T A) m) m (lift_snd _ _) a b α th s₀)
    (hs₁ : IsTwistPull A L (lift (fst T A) m) m (lift_snd _ _) a b α' th' s₁) (ht' : IsActOf A L a θ' s₁ t') :
    IsActOf A L a θ s₀ (SecM.toSec A (c • SecM.ofSec A t')) := by sorry
