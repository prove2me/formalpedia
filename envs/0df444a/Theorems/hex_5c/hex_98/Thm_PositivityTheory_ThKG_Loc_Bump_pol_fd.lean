-- Prove2me | Theorems.hex_5c.hex_98.Thm_PositivityTheory_ThKG_Loc_Bump_pol_fd
-- name    : PositivityTheory.ThKG.Loc.Bump.pol_fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:32:42.897164+00:00
-- url     : https://prove2.me/theorems/5c983432-efb3-5b13-9eda-fb23f85b2b26
-- title:
--   Bump: pol fd
-- statement:
--   The Bump construction uses the pol fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SlicePol.lean#L143-L288
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ArchimedeanBumps/SlicePol.lean#L143-L288

import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_f9.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SlicePol
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKCT PositivityTheory.ThKF GlobalTheory.RealLift GlobalTheory.FockAlg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
variable {M : Model σ X W} {M₁ : Model σ X₁ W₁} {H : Plane E n n₁} {H' : Plane E d d₁} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁}
  {u : (AE F E)ˣ → Matrix (Fin n) (Fin d) (AE F E)} {ei ev}

theorem PositivityTheory.ThKG.Loc.Bump.pol_fd (hA : ActsLaws) (hD : DerEx) (hV : VacLine) (hF : FockEx) (hFr : FrameEx) (hE : EvAdm) (hH : ArchHeis) (hU : ArchUniq)
    (hc : Cfg B M M₁ H H' e u) (hl : IsEvLoc M M₁ e ei ev) {lift} (hL : IsLift σ B lift)
    (V : Submodule ℂ (SInf F (Fin n × Fin d))) [FiniteDimensional ℂ V] (hP : V ≤ M.Pol B.ψ B.emb) :
    ∃ V₁ : Submodule ℂ (SInf F (Fin n₁ × Fin d₁)), FiniteDimensional ℂ V₁ ∧ V₁ ≤ M₁.Pol B.ψ B.emb ∧
      ∀ g ∈ V, ∀ c, ei (opI (M.co.rho B.ψ (lift c • u 1)) g) ∈ V₁ := by sorry
