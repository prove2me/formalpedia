-- Prove2me | Theorems.hex_9c.hex_a9.Thm_P2M_ChowFormHeightComparison__CF_P_Ch_germ_eval_51c5be844a79
-- name    : P2M_ChowFormHeightComparison__CF_P_Ch_germ_eval_51c5be844a79
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:14:57.998233+00:00
-- url     : https://prove2.me/theorems/9ca9d45e-cc50-5f12-b78c-84cd5e39a31c
-- title:
--   P2 M Chow Form Height Comparison  CF P Ch germ eval 51c5be844a79: P2 M Chow Form Height Comparison  CF P Ch germ eval 51c5be844a79
-- statement:
--   The P2 M Chow Form Height Comparison  CF P Ch germ eval 51c5be844a79 construction uses the P2 M Chow Form Height Comparison  CF P Ch germ eval 51c5be844a79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L118-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/SpecializesIff.lean#L118-L134

import Definitions.hex_fb.hex_4f.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_GenIdeal
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Definitions.hex_b7.hex_52.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_SpecializesIff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal relComps localMult)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.P
open ChowFormHeightComparison₂.CF.A
variable {R : Type} [CommRing R] {Z : Scheme.{0}} {B : LB Z} {m : ℕ} {p : Z ⟶ Sp R} {s : Fin m → B.Sec}
variable {k : Fin m} {t : Fin m → Γ(Z, nonzeroLocus (s k))}

theorem P2M_ChowFormHeightComparison__CF_P_Ch_germ_eval_51c5be844a79 (h : Ch p s k t) {z : Z} (hz : z ∈ nonzeroLocus (s k)) {i : B.ι} (hi : z ∈ B.U i) {d : ℕ}
    {g : MvPolynomial (Fin m) R} (hg : g.IsHomogeneous d) :
    (Z.presheaf.germ _ z hi).hom (eval₂Hom (algX p (B.U i)) (fun j => (s j).f i) g) =
      (Z.presheaf.germ _ z hz).hom (eval₂Hom (algX p _) t g) * (Z.presheaf.germ _ z hi).hom ((s k).f i) ^ d := by sorry

alias «ChowFormHeightComparison₂».«CF».«P».«Ch».«germ_eval» := P2M_ChowFormHeightComparison__CF_P_Ch_germ_eval_51c5be844a79
