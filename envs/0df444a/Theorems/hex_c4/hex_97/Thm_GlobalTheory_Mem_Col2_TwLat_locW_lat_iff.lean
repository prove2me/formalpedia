-- Prove2me | Theorems.hex_c4.hex_97.Thm_GlobalTheory_Mem_Col2_TwLat_locW_lat_iff
-- name    : GlobalTheory.Mem.Col2.TwLat.locW_lat_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T10:52:23.367329+00:00
-- url     : https://prove2.me/theorems/c497c740-4ace-56c6-959a-408a807c83ac
-- title:
--   Tw Lat: loc W lat iff
-- statement:
--   The Tw Lat construction uses the loc W lat iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupleIntegralFormsRowPlaceByPlace.lean#L34-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupleIntegralFormsRowPlaceByPlace.lean#L34-L65

import Mathlib
import Definitions.hex_2b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EWtApply
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UfGLRatHom
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_3f.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemLocWHlatIff
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_f1.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupleIntegralFormsRowPlaceByPlace
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TwLat
open GlobalTheory.Mem.Col2.RowTie
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n) (h : (S.fam emb lam).Ok)

theorem GlobalTheory.Mem.Col2.TwLat.locW_lat_iff (hS : S.Ok) {G : ι → Matrix (Fin n) (Fin n) ℂ} {sh : ι → ℤ} (hsh : sh = shiftOf lam) {e : ι → E →+* ℂ}
    (he : e = embAt σ emb) (Pl : Rows.Places K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 K))
    (hval : ∀ w (x : K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ)) (w : Pl.Pl)
    (Sp : AddSubgroup (MvPolynomial (ι × Fin n × Fin n) ℂ))
    (hSp : ∀ Q, Q ∈ Sp ↔ ∃ z₀ ∈ Formalism.HermitianLatticesTheory.localization₂ (pw w).asIdeal (delStd K lam), Q = MvPolynomial.map σ z₀)
    (lat : S.Cl → Submodule (𝓞 E) (Fin n → E)) (hlat : ∀ c, S.Lsh c.1 (S.rep c) = lat c) (x : (S.hlat emb lam h).V) :
    x ∈ locW Pl w (S.hlat emb lam h).L ↔ ∀ (c : S.Cl) (B : GL (Fin n) E), IsLocBasis (Pl.resChar w) (lat c : Set _) B →
      ∃ Q ∈ Sp, (show Frames G → ℂ from S.embF emb σ lam h x c) =
        fnOf G sh (Formalism.L2.Forms.atInf e (B⁻¹ : GL (Fin n) E).1) Q := by sorry
