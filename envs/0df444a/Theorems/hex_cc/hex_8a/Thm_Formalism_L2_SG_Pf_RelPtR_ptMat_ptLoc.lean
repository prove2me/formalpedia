-- Prove2me | Theorems.hex_cc.hex_8a.Thm_Formalism_L2_SG_Pf_RelPtR_ptMat_ptLoc
-- name    : Formalism.L2.SG.Pf.RelPtR.ptMat_ptLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:46:10.283011+00:00
-- url     : https://prove2.me/theorems/cc8a149c-acd0-5586-b0e7-827548556b8a
-- title:
--   Rel Pt R: pt Mat pt Loc
-- statement:
--   The Rel Pt R construction uses the pt Mat pt Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RelPtR.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/RelPtR.lean#L58-L64

import Mathlib
import Definitions.hex_28.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BDataOfR
import Definitions.hex_95.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RelPtR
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RelPtR
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {θ : ℝ} (C : Choice X θ)

theorem Formalism.L2.SG.Pf.RelPtR.ptMat_ptLoc (τ : D.what₂.Tau) (w : Point D.host.E (D.R.rS + 1)) (a b : Fin (D.R.rS + 1)) :
    ptMat (ptLoc D τ w) a b = ((rhoF D a * rhoF D b : ℝ) : ℂ) * embS D τ (ptMat w a b) := by sorry
