-- Prove2me | Theorems.hex_cc.hex_2b.Thm_PositivityTheory_Sph_fix_of
-- name    : PositivityTheory.Sph.fix_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:41:02.51994+00:00
-- url     : https://prove2.me/theorems/cc2b57a0-71fa-5438-8672-18b0a5e18669
-- title:
--   Sph: fix of
-- statement:
--   The Sph construction uses the fix of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/UnrAtDiv.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/UnrAtDiv.lean#L25-L37

import Definitions.hex_df.hex_44.Def_Development_WeilBound_ThetaLifts_SphericalLattices_HoweDefs
import Definitions.hex_4e.hex_c1.Def_Development_WeilBound_ThetaLifts_DoubleEigenvalues_DblEigenW
import Definitions.hex_61.hex_0e.Def_Development_WeilBound_ThetaLifts_SphericalLattices_UnrAtDiv
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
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
open PositivityTheory PositivityTheory.Sph
open scoped Matrix
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes PositivityTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}

theorem PositivityTheory.Sph.fix_of {B : Base F E} (hB : B.IsGood σ) {X : Spc F E n} {W : Spc F E d} {r s r' s' : ℕ} (hX : X.IsHerm σ B r s)
    (hW : W.IsSkew σ B r' s') {M : Model σ X W} (hM : M.IsGood B.ψ) {χX χW : Chr F E} {om : Rep σ X W}
    (hw : M.IsWeil B.ψ χX χW om) {v : Pl F} (hX' : ∀ u : HeightOneSpectrum (𝓞 E), u.under (𝓞 F) = v → UnrAt χX u)
    (hW' : ∀ u : HeightOneSpectrum (𝓞 E), u.under (𝓞 F) = v → UnrAt χW u)
    {ω : UA σ X.J × UA σ W.J → Module.End ℂ (Fn F n d v)} {ρ : Matrix (Fin n) (Fin d) (AE F E) → Module.End ℂ (Fn F n d v)}
    (hL : IsLocRep M B.ψ om v ω ρ) :
    (∀ g ∈ KAt σ X v, ω (g, 1) (M.vac v) = M.vac v) ∧ (∀ k ∈ KAt σ W v, ω (1, k) (M.vac v) = M.vac v) := by sorry
