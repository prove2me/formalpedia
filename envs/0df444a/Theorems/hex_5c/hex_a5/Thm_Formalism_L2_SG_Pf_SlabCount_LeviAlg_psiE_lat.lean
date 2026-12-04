-- Prove2me | Theorems.hex_5c.hex_a5.Thm_Formalism_L2_SG_Pf_SlabCount_LeviAlg_psiE_lat
-- name    : Formalism.L2.SG.Pf.SlabCount.LeviAlg.psiE_lat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:25:56.522376+00:00
-- url     : https://prove2.me/theorems/5ca5e297-2f76-5c12-9ca2-03fafd34c9f1
-- title:
--   Levi Alg: psi E lat
-- statement:
--   The Levi Alg construction uses the psi E lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabCountPfLeviAlg.lean#L305-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabCountPfLeviAlg.lean#L305-L314

import Definitions.hex_b5.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviSteps
import Definitions.hex_20.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviAlg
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Full
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.SlabCount.LeviAlg
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u' : D.what₂.Word}

theorem Formalism.L2.SG.Pf.SlabCount.LeviAlg.psiE_lat {σ : (VS D).V ≃ₗ[D.host.E] (VS D).V} (hσ : Gd X u' σ) (hσ' : Gd X u' σ⁻¹)
    {Λ : Submodule (𝓞 D.host.E) (VS D).V} (hΛ : Formalism.HermitianLatticesTheory.gmap σ Λ = Λ) :
    Formalism.HermitianLatticesTheory.gmap (psiE σ hσ hσ') (LW X u' Λ) = LW X u' Λ := by sorry
