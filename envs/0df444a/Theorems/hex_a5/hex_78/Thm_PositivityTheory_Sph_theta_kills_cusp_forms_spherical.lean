-- Prove2me | Theorems.hex_a5.hex_78.Thm_PositivityTheory_Sph_theta_kills_cusp_forms_spherical
-- name    : PositivityTheory.Sph.theta_kills_cusp_forms_spherical
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:34:33.222513+00:00
-- url     : https://prove2.me/theorems/a578cf4e-204f-5c43-9fb4-0b7f208e0ea2
-- title:
--   Sph: theta kills cusp forms spherical
-- statement:
--   The Sph construction uses the theta kills cusp forms spherical property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/ThetaKillsCuspFormsSpherical.lean#L154-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/ThetaKillsCuspFormsSpherical.lean#L154-L203

import Definitions.hex_3c.hex_90.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Kills0Of
import Definitions.hex_86.hex_62.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_KillInf
import Definitions.hex_f4.hex_b1.Def_Development_WeilBound_ThetaLifts_Reductions_JoinDef
import Definitions.hex_64.hex_fa.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaSubSup
import Definitions.hex_3f.hex_88.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ProperKilled
import Definitions.hex_ea.hex_be.Def_Development_WeilBound_ThetaLifts_SphericalLattices_ThetaKillsCuspFormsSpherical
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

theorem PositivityTheory.Sph.theta_kills_cusp_forms_spherical (hT : ThetaBasic) (hW : WeilConv) (hc : SoCont) (hS : SqInt) (hD : KDecay) (hK : KCoinv) (hC : ICont)
    (hO : ArchOp) (hL : ArchLie) (hQ : ArchUniq) (hAi : RadMax) (hSph : SphTri) (hH : PositivityTheory.ThKR.JoinTri)
    (hSo : SoCoinv) : Kills := by sorry
