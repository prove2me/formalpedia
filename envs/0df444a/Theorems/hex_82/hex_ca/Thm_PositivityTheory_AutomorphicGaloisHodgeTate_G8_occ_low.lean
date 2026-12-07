-- Prove2me | Theorems.hex_82.hex_ca.Thm_PositivityTheory_AutomorphicGaloisHodgeTate_G8_occ_low
-- name    : PositivityTheory.AutomorphicGaloisHodgeTate.G8.occ_low
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:48:02.992485+00:00
-- url     : https://prove2.me/theorems/82ca4056-259f-572e-97db-1bdcf0afcdfb
-- title:
--   G8: occ low
-- statement:
--   The G8 construction uses the occ low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/JumpOf.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/GoodCoverEigenspaces/JumpOf.lean#L11-L32

import Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
import Definitions.hex_6c.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalV GlobalTheory.HTLink GlobalTheory.HodgeCoh GlobalTheory.EtC GlobalTheory.Pst
open UpperTheory.Gal.Int.Geo GlobalTheory.WeilDeligne GlobalTheory.HeckeGal
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8

theorem PositivityTheory.AutomorphicGaloisHodgeTate.G8.occ_low (hS : CrystallineSemistableComparison.HTSpecB.HTSpecGood) (h5 : LocalMat) (h6 : CoverLow) (h8 : BCTower) (h9 : LocE)
    {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
    {H : HTower E} {θ : H.Γ → Qbar l} {w : HeightOneSpectrum (𝓞 E)} {C : Cover H θ (Ow w)} (D : LowData C) (hN : Nice (low D))
    (θ₁ : (low D).Γ → Qbar l) {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
    (Bw : LocBridge l E Ω Gw O) (τK : E →+* ↥Bw.Kw.1) (hτ : ∀ x, (τK x : Qbar l) = Bw.j (algebraMap E Ω x))
    (hi : ∀ x : Ow w, ‖(τK (x : E) : Qbar l)‖ ≤ 1) (b : ℕ)
    (hb : HOcc (bcAlong (low D) ((ι.toRingHom.comp (algebraMap ↥Bw.Kw.1 (Qbar l))).comp τK)) (fun g => ι (θ₁ g)) b)
    {d : ℕ} (ρ : (Ω ≃ₐ[E] Ω) →* GL (Fin d) (Qbar l)) (hρ : IsMat l (low D) Ω (Qbar l) θ₁ ρ) :
    HTOcc (K := Bw.Kw) (fun σ => (ρ (Bw.e.symm σ : Gw)).val) b := by sorry
