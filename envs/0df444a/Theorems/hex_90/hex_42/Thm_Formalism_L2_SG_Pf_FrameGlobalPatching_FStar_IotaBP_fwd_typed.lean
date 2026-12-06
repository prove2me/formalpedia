-- Prove2me | Theorems.hex_90.hex_42.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_IotaBP_fwd_typed
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP.fwd_typed
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:37:21.756158+00:00
-- url     : https://prove2.me/theorems/90423a42-f9d5-5ae3-a16a-3eadaf85a077
-- title:
--   Iota BP: fwd typed
-- statement:
--   The Iota BP construction uses the fwd typed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIIota.lean#L66-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIIota.lean#L66-L124

import Mathlib
import Definitions.hex_19.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIotaB
import Definitions.hex_c0.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIIota
import Theorems.hex_f0.hex_65.Thm_Formalism_FourierDecayAlt_P_AveragedKernelSums_orth
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open BwdCut BwdBetaCut BwdNP BetaI IotaBP
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP
set_option maxHeartbeats 1000000

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.IotaBP.fwd_typed (p : PlF D) (g : Loc.SplitG (Zd.M p).L) (hsp : (Zd.M p).split = some g)
    (γ : TermDef.Term D u u' F0 what₂) (F'₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
    (Λ₂ : Submodule (𝓞 D.host.E) (VS D).V)
    (φ' : (locH Zd p).Wb (tLoc Zd p γ).f' ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb (locF' Zd p F'₂))
    (hR : Prod.map φ' (LinearEquiv.refl (D.s.atP p).Ep ((locH Zd p).Wb (tLoc Zd p γ).f)) ''
      (locH Zd p).iotaGraph g (tLoc Zd p γ) = (locH Zd p).iotaGraph g (t2 Zd p γ F'₂ Λ₂))
    (β₀ β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hPin : ∀ (m : (VS D).V) (hm : baseChange₂ D p m ∈ (locH Zd p).perp ((locH Zd p).X (tLoc Zd p γ).f'))
      (hm₂ : baseChange₂ D p (β₀ m) ∈ (locH Zd p).perp ((locH Zd p).X (locF' Zd p F'₂))),
      m ∈ orth (VS D) (Xsp (repF γ)) →
      φ' ((locH Zd p).mkW (tLoc Zd p γ).f' ⟨baseChange₂ D p m, hm⟩) = (locH Zd p).mkW (locF' Zd p F'₂) ⟨baseChange₂ D p (β₀ m), hm₂⟩)
    (hβ₀o : ∀ m ∈ orth (VS D) (Xsp (repF γ)), β₀ m ∈ orth (VS D) (Xsp (liftF F'₂)))
    (hβo : ∀ m ∈ orth (VS D) (Xsp (repF γ)), β m ∈ orth (VS D) (Xsp (liftF F'₂)))
    (hβd : ∀ m ∈ orth (VS D) (Xsp (repF γ)), β₀ m - β m ∈ Xsp (liftF F'₂))
    (hβX : ∀ y ∈ Xsp (repF γ), β y ∈ Xsp (liftF F'₂)) (hβΛ : ∀ y ∈ γ.lam, β y ∈ Λ₂)
    (hu : ∀ a, IsUnit (TermLoc.sgnP D p a * frFac Zd.δ p a))
    (hXo : Xsp (lf D F0) ≤ orth (VS D) (Xsp (lf D F0))) (hXo' : Xsp (repF γ) ≤ orth (VS D) (Xsp (repF γ)))
    (hA2 : ∀ w ∈ lattice₂ D Zd.M p Λ₂, w ∈ (locH Zd p).X (tLoc Zd p γ).f → w ∈ lattice₂ D Zd.M p (XLam Λ₂ (lf D F0)))
    (hB2 : ∀ w ∈ lattice₂ D Zd.M p Λ₂, w ∈ (locH Zd p).X (locF' Zd p F'₂) →
      w ∈ lattice₂ D Zd.M p (XLam Λ₂ (liftF F'₂)))
    {x' l l₂ μ ξ ξ' : (VS D).V} (hx'Λ : x' ∈ γ.lam) (hx'o : x' ∈ orth (VS D) (Xsp (repF γ))) (hlΛ : l ∈ γ.lam)
    (hlo : l ∈ orth (VS D) (Xsp (lf D F0))) (hl₂Λ : l₂ ∈ Λ₂) (hl₂o : l₂ ∈ orth (VS D) (Xsp (lf D F0)))
    (hll₂ : l - l₂ ∈ Xsp (lf D F0)) (hμ : μ ∈ γ.lam) (hξ : ξ ∈ XLam γ.lam (lf D F0)) (hξ' : ξ' ∈ XLam γ.lam (repF γ))
    (heq : l - x' = ((gS D : ℕ) : D.host.E) • μ + ξ + ξ') :
    baseChange₂ D p (l₂ - β x') ∈ lattice₂ D Zd.M p (NgX Λ₂ (gS D) (lf D F0) (liftF F'₂)) := by sorry
