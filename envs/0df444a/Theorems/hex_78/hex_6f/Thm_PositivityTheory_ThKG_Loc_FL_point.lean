-- Prove2me | Theorems.hex_78.hex_6f.Thm_PositivityTheory_ThKG_Loc_FL_point
-- name    : PositivityTheory.ThKG.Loc.FL.point
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:38:23.861433+00:00
-- url     : https://prove2.me/theorems/786fd923-4bfb-58ef-bdcf-7fa9fb1e2ee5
-- title:
--   FL: point
-- statement:
--   The FL construction uses the point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/FLocBOf.lean#L21-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/FLocBOf.lean#L21-L82

import Definitions.hex_99.hex_d0.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_SpanSoLoc
import Definitions.hex_0e.hex_4b.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_KAtCompact
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_56.hex_7a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_FLocBOf
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.FL
open scoped TensorProduct NNReal Matrix nonZeroDivisors GlobalTheory.VacAny Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LatVac PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Fin PositivityTheory.ThKCT
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d n₁ d₁ : ℕ}
  {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁}
attribute [local instance] PositivityTheory.ThK.kc_ring PositivityTheory.ThK.adele_t2Space PositivityTheory.ThK.kc_smul
variable {B : Base F E} {M : Model σ X W} {M₁ : Model σ X₁ W₁} {H : Plane E n n₁} {H' : Plane E d d₁} {v : Pl F}

theorem PositivityTheory.ThKG.Loc.FL.point {e ei ev} (hc : Cfg B M M₁ H H' e (shiftB σ H H')) (he : IsEv B M M₁ H.ι H'.ι (isoB H H') e)
    (h : IsEvLoc M M₁ e ei ev) {om : Rep σ X W} {om₁ : Rep σ X₁ W₁} {χX χW : Chr F E} {rX rW : ℝ}
    (hx : Mix2 H H' χX χW rX rW om om₁ e) {ω ρ ω₁ ρ₁} (L : PositivityTheory.ThK.IsLocRep M B.ψ om v ω ρ)
    (L₁ : PositivityTheory.ThK.IsLocRep M₁ B.ψ om₁ v ω₁ ρ₁) (l : Fl F v n₁ d₁ →ₗ[ℂ] ℂ) (hl : augAt om₁ v ≤ LinearMap.ker l)
    {u m : UA σ X.J} (hu : u ∈ unip σ X H) (hu' : u ∈ UAt σ X (evFin F v)) {t g₁} (hm : IsLevi (W₁ := X₁) H t g₁ m)
    (hm' : m ∈ UAt σ X (evFin F v)) (hg : g₁ ∈ UAt σ X₁ (evFin F v)) {ψ} (hψ : ψ ∈ SB _) (a : (AE F E)ˣ) :
    l (ev v (rv B M v (idem F v • shiftB σ H H' a) (ω (u * m, 1) ψ))) =
      (χW t : ℂ) * (((absE F E t : ℝ) ^ rX : ℝ) : ℂ) * l (ev v (rv B M v (idem F v • shiftB σ H H' (t * a)) ψ)) := by sorry
