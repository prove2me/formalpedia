-- Prove2me | Theorems.hex_cb.hex_36.Thm_GlobalTheory_FitMatch_genRel_of_gauge
-- name    : GlobalTheory.FitMatch.genRel_of_gauge
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T09:44:54.574357+00:00
-- url     : https://prove2.me/theorems/cb362ed7-73a9-5217-911b-b92cf6a758da
-- title:
--   Fit Match: gen Rel of gauge
-- statement:
--   The Fit Match construction uses the gen Rel of gauge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ModelIsoOfValuedAgreementOverField.lean#L18-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ModelIsoOfValuedAgreementOverField.lean#L18-L43

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_ed.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelIsoOfValuedAgreementOverField
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
open GlobalTheory GlobalTheory.FitMatch
open GlobalTheory.ArcPull GlobalTheory.ArcDataDescent
variable {F F' : Type} [Field F] [Field F'] {B B₀ Y Y₀ : Scheme.{0}} {M : LB B} {M₀ : LB B₀} {φ : B ⟶ B₀}

theorem GlobalTheory.FitMatch.genRel_of_gauge {w : LB.Iso M (M₀.pull φ)} (hw : w.IsGen) {K : Type} [Fintype K] {pt : K → (Sp F ⟶ B)}
    {pt₀ : K → (Sp F ⟶ B₀)} {ε : K → ℤ} {t : LB.Gen (LB.LinComb M pt ε)} {t₀ : LB.Gen (LB.LinComb M₀ pt₀ ε)}
    (ht : t.IsGen) (ht₀ : t₀.IsGen) (x : Fˣ) (hp : ∀ k, pt k ≫ φ = pt₀ k) (z : Sp F) {J J'} (hJ : Good M₀ z J)
    (hJ' : Good M z J')
    (H : (∏ k, om w z J J' (pt k) ^ ε k) * val t (𝟙 _) z J' = Units.map (toStk z).toMonoidHom x * val t₀ (𝟙 _) z J) :
    GenRel w t t₀ (x : F) := by sorry
