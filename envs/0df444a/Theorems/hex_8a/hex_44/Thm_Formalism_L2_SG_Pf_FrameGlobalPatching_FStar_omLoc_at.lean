-- Prove2me | Theorems.hex_8a.hex_44.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_omLoc_at
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.omLoc_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:43:04.274079+00:00
-- url     : https://prove2.me/theorems/8a441bd8-44cb-553f-9495-611ba0331ee0
-- title:
--   FStar: om Loc at
-- statement:
--   The FStar construction uses the om Loc at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarOmLocPf.lean#L251-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarOmLocPf.lean#L251-L274

import Mathlib
import Definitions.hex_a8.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmPart
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_65.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarOmLocPf
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span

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
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
open OmP
open OmL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
variable (u u' F0 what₂)

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.omLoc_at (p : PlF D) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (Gγ G₂ : Fin (D.R.rS + 1) → (VS D).V)
    {Ωγ Ω₂ : (VS D).V} (hsγ : Ωγ ∈ Submodule.span D.host.E (Set.range Gγ))
    (hs₂ : Ω₂ ∈ Submodule.span D.host.E (Set.range G₂))
    (hγ : ∀ a, (VS D).hT (F0.fvec a) Ωγ = if a = Fin.last D.R.rS then 1 else 0)
    (h₂ : ∀ a, (VS D).hT (F0.fvec a) Ω₂ = if a = Fin.last D.R.rS then 1 else 0)
    (hunγ : IsUnit ((locH Zd p).Zhat (fL Zd p F0) (gL Zd p Gγ)).det)
    (hun2 : IsUnit ((locH Zd p).Zhat (fL Zd p F0) (gL Zd p G₂)).det)
    (hs : (locH Zd p).SendsTo (LinearEquiv.refl _ _ : (locH Zd p).Wb (fL Zd p F0) ≃ₗ[(D.s.atP p).Ep]
        (locH Zd p).Wb (fL Zd p F0)).toLinearMap
      ((locH Zd p).Dl (fL Zd p F0) (gL Zd p G₂) (D.R.rS + 1)) ((locH Zd p).Dl (fL Zd p F0) (gL Zd p Gγ) (D.R.rS + 1))
      ((locH Zd p).om' (fL Zd p F0) (gL Zd p Gγ)) ((locH Zd p).om' (fL Zd p F0) (gL Zd p G₂))) :
    Ω₂ - Ωγ ∈ F0.X := by sorry
