-- Prove2me | Theorems.hex_81.hex_c2.Thm_PositivityTheory_Sph_killFin3
-- name    : PositivityTheory.Sph.killFin3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:33:15.358481+00:00
-- url     : https://prove2.me/theorems/81c2f203-336d-542e-9c8f-029bae2974a7
-- title:
--   Sph: kill Fin3
-- statement:
--   The Sph construction uses the kill Fin3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/ThetaKillsCuspFormsSpherical.lean#L19-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/ThetaKillsCuspFormsSpherical.lean#L19-L152

import Definitions.hex_3c.hex_90.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Kills0Of
import Definitions.hex_86.hex_62.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_KillInf
import Definitions.hex_f4.hex_b1.Def_Development_WeilBound_ThetaLifts_Reductions_JoinDef
import Definitions.hex_64.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaSubSup
import Definitions.hex_3f.hex_88.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ProperKilled
import Definitions.hex_ea.hex_be.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaKillsCuspFormsSpherical
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bb.hex_69.Thm_PositivityTheory_ThKF_L2_emb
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
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThK PositivityTheory.ThKF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
  {B : Base F E} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W} {r q r' q' : ℕ}

theorem PositivityTheory.Sph.killFin3 (hU : Unimod) (hT : ThetaBasic) (hP : PureAct) (hL : LocCpt) (hp : IsPair B M χX χW om r q r' q') {𝓒}
    (hc : Cls B M om 𝓒) (v : Pl F) (hsa : SphAt M B.ψ om v ∨ IrrAt om v) {N}
    (hN : GlobalTheory.Published.ThetaSub om v N) (hNe : N ≠ SB _)
    {f} (hf : f ∈ M.Pol B.ψ B.emb) {φ} (h1 : ∀ u, φ u ∈ SB _) (h2 : ∀ᶠ u in cofinite, φ u = M.vac u)
    (h𝓒 : ∀ x ∈ SB _, pure f (upd φ v x) ∈ 𝓒) (hv : φ v ∈ N) : M.I om (pure f φ) = 0 := by sorry
