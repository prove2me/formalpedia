-- Prove2me | Theorems.hex_d8.hex_5e.Thm_GlobalTheory_ArcQ_ThetaAlongCmp_gs_onOpens
-- name    : GlobalTheory.ArcQ.ThetaAlongCmp.gs_onOpens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:23:58.327228+00:00
-- url     : https://prove2.me/theorems/d85e0f0c-3112-52f6-a46b-97c2ef3fcd70
-- title:
--   Theta Along Cmp: gs on Opens
-- statement:
--   The Theta Along Cmp construction uses the gs on Opens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ArcWitnessThetaPullback.lean#L191-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ArcWitnessThetaPullback.lean#L191-L210

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ArcFramePointTruncation
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_7a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ArcWitnessThetaPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.ThetaAlongCmp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l}
variable {V : Type} [CommRing V] {x : Sp V ⟶ Xo.X} {G : SAB H (Sp V)} {B B₁ B₂ : Scheme.{0}} {t : SAB H B}
  {t₁ : SAB H B₁} {T : SAB H B₂} {f : Sp V ⟶ B} {p : B₁ ⟶ Xo.X} {q : B₁ ⟶ B₂} {χ : B ⟶ B₂} {u : Sp V ⟶ B₁}
  (m1 : SABMap G Xo.univ.t x) (m2 : SABMap G t f) (n0 : SABMap t₁ Xo.univ.t p) (n1 : SABMap t₁ T q)
  (n2 : SABMap t T χ) (m : SABMap G t₁ u)

theorem GlobalTheory.ArcQ.ThetaAlongCmp.gs_onOpens {g₁ : Gx x ⟶ t₁.G.left} {g₂ : Gx x ⟶ t.G.left}
    {w₀ : LB.Iso t₁.PP.L (Xo.univ.t.PP.L.pull n0.φ)} {w₁ : LB.Iso t₁.PP.L (T.PP.L.pull n1.φ)}
    {w₂ : LB.Iso t.PP.L (T.PP.L.pull n2.φ)} {σ : Out.H0 t.PP.L 1} {θ : LB.Sec t.PP.L} (hσ : SectionOfLineBundleOne σ θ)
    (s : LB.Sec (PPx x)) (j : T.PP.L.ι) (k : t.PP.L.ι) (k₁ : t₁.PP.L.ι) (j₀ : Xo.univ.t.PP.L.ι) (U : (Gx x).Opens)
    (h₀ : U ≤ g₁ ⁻¹ᵁ (LB.div (Xo.univ.t.PP.L.pull n0.φ) t₁.PP.L).U (fun _ => j₀, k₁))
    (h₁ : U ≤ g₁ ⁻¹ᵁ (LB.div (T.PP.L.pull n1.φ) t₁.PP.L).U (fun _ => j, k₁))
    (h₂ : U ≤ g₂ ⁻¹ᵁ (LB.div (T.PP.L.pull n2.φ) t.PP.L).U (fun _ => j, k))
    (h₃ : U ≤ g₂ ⁻¹ᵁ LB.wchart t.PP.L (fun _ : Fin 1 => 𝟙 t.G.left) (fun _ => k))
    (h₄ : U ≤ (PPx x).U (fun _ => j₀)) {Z : Scheme.{0}} (r : Z ⟶ Gx x) (z : Z) (hz : r z ∈ U) :
    gs r z U ((g₁.appLE _ _ h₁).hom (w₁.s (fun _ => j, k₁)).val * resG _ h₄ (s.f (fun _ => j₀))) =
        (gw w₁ (r ≫ g₁) z j k₁).val * gs r z _ (s.f (fun _ => j₀)) ∧
      gs r z U ((g₁.appLE _ _ h₀).hom (w₀.s (fun _ => j₀, k₁)).val *
          (g₂.appLE _ _ h₂).hom (w₂.s (fun _ => j, k)).val * (g₂.appLE _ _ h₃).hom (σ.f (fun _ => k))) =
        (gw w₀ (r ≫ g₁) z j₀ k₁).val * (gw w₂ (r ≫ g₂) z j k).val * gs (r ≫ g₂) z _ (θ.f k) := by sorry
