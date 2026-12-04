-- Prove2me | Theorems.hex_94.hex_5b.Thm_GlobalTheory_Vanishing_vanishing_baseChange
-- name    : GlobalTheory.Vanishing.vanishing_baseChange
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:28:54.807485+00:00
-- url     : https://prove2.me/theorems/945b89e0-3ca4-5a12-b848-87ffd2dea6ce
-- title:
--   Vanishing: vanishing base Change
-- statement:
--   The Vanishing construction uses the vanishing base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishesToPullChartIffOfFlat.lean#L540-L579
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishesToPullChartIffOfFlat.lean#L540-L579

import Mathlib
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_da.hex_53.Thm_GlobalTheory_Vanishing_VanishesTo_pullChart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull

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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.Adelic (cutIdeal)
open H0
variable {k k' : Type} [CommRing k] [CommRing k'] {Y Y' T : Scheme.{0}} {φ : Y' ⟶ Y}

theorem GlobalTheory.Vanishing.vanishing_baseChange {E E' : Type} [Field E] [Field E'] {σ : E →+* E'} {p : Y ⟶ Sp E}
    {p' : Y' ⟶ Sp E'} (H : IsPullback φ p' p (spMap σ)) {L : LB Y} (hL : L.IsLB) :
    (∀ {ι : Type} (s : ι → L.Sec),
      (∀ z, stalkId (cutIdealPull φ hL s) z =
        (stalkId (cutIdeal hL s) (φ z)).map (φ.stalkMap z).hom) ∧
      ∀ {B : LB Y} {B' : LB Y'}, B'.IsLB → ∀ (a : ChartPull B' B φ) (O : Y.Opens) (n : ℕ),
        (∀ f : H0 p B O, VanishesTo (cutIdealPull φ hL s) n (pullChart a H.w le_rfl f) ↔
          VanishesTo (cutIdeal hL s) n f) ∧
        ∀ V : Submodule E (H0 p B O),
          Fil (cutIdealPull φ hL s) n (Submodule.span E' (pullChart (O := O) a H.w le_rfl '' V)) =
            Submodule.span E' (pullChart (O := O) a H.w le_rfl '' Fil (cutIdeal hL s) n V)) ∧
    ∀ {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) {A B : LB Y} {A' B' : LB Y'}
      (hA : A.IsLB) (hB : B.IsLB) (hA' : A'.IsLB) (hB' : B'.IsLB) (a : ChartPull A' A φ)
      (b : ChartPull B' B φ) (s : Fin D → L.Sec) (hS : Etale ((cutIdeal hL s).subschemeι ≫ p))
      (e : (LB.div A (tw B L D)).Sec) (he : SuppIn (nonzeroLocus e) (cutIdeal hL s)) {O : Y.Opens}
      (hO : SuppIn O (cutIdeal hL s)),
      haveI := smooth_baseChange H D
      (∀ (n : ℤ) (m : H0 p (tw (tens K.bundle A) L n) O),
        Res (K.baseChange H) (LB.isLB_pull hL φ) hA' hB' (fun i => secPull (s i) φ)
            (etale_baseChange H (stalkId_cutIdeal_secPull hL s) hS) n
            (pullQuotSec (GlobalTheory.chartPullPull L φ) a b e)
            (suppIn_pullQuotSec _ a b s hL _ hA' hB' e he)
            (hO.preimage (stalkId_cutIdeal_secPull hL s)) (pullAdj H K a n m) =
          pullCut H hL b s n (Res K hL hA hB s hS n e he hO m)) ∧
      ∀ {n d : ℤ} {r : ℕ} (h : n + r = d) (V : Submodule E (H0 p (tw (tens K.bundle A) L d) O))
        (f : Fil (cutIdeal hL s) r V),
        sym (K.baseChange H) (LB.isLB_pull hL φ) hA' hB' (fun i => secPull (s i) φ)
            (etale_baseChange H (stalkId_cutIdeal_secPull hL s) hS)
            (pullQuotSec (GlobalTheory.chartPullPull L φ) a b e)
            (suppIn_pullQuotSec _ a b s hL _ hA' hB' e he)
            (hO.preimage (stalkId_cutIdeal_secPull hL s)) h
            (Submodule.span E' (pullAdj H K a d '' V))
            ⟨pullAdj H K a d f.1, pullChart_mem_Fil H hL s _ f⟩ =
          fun α => pullCut H hL b s n (sym K hL hA hB s hS e he hO h V f α) := by sorry
