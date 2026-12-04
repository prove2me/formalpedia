-- Prove2me | Theorems.hex_53.hex_d9.Thm_Formalism_L2_SG_Pf_SlabCount_LeviAlg_mem_LW
-- name    : Formalism.L2.SG.Pf.SlabCount.LeviAlg.mem_LW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:26:02.448245+00:00
-- url     : https://prove2.me/theorems/53d96658-3ee5-540d-ba2a-4efdeef0ae79
-- title:
--   Levi Alg: mem LW
-- statement:
--   The Levi Alg construction uses the mem LW property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabCountPfLeviAlg.lean#L280-L292
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/SlabCountPfLeviAlg.lean#L280-L292

import Definitions.hex_b5.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviSteps
import Definitions.hex_20.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfLeviAlg
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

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

theorem Formalism.L2.SG.Pf.SlabCount.LeviAlg.mem_LW {Λ : Submodule (𝓞 D.host.E) (VS D).V} {y : Wsp X u'} :
    y ∈ LW X u' Λ ↔ ∃ x, x ∈ Λ ∧ x ∈ orth (VS D) (XS X) ∧ piWL X u' x = y := by sorry
