-- Prove2me | Theorems.hex_5f.hex_67.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_wittFam
-- name    : Formalism.L2.SG.RealObj.InfCut.PtRepPf.wittFam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:53:25.386506+00:00
-- url     : https://prove2.me/theorems/5f671929-d38c-5278-94ae-df692ced4a55
-- title:
--   Pt Rep Pf: witt Fam
-- statement:
--   The Pt Rep Pf construction uses the witt Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfA.lean#L137-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/StepPtRepPfA.lean#L137-L191

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_7b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.PtRepPf
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.PtRepPf.wittFam {ι : Type*} [Fintype ι] (s t : ι → Fin n → ℂ) (hs : LinearIndependent ℂ s)
    (ht : LinearIndependent ℂ t) (hG : ∀ i j, hJ ε (t i) (t j) = hJ ε (s i) (s j)) :
    ∃ g : Formalism.REAL.UJ ε, ∀ i, uMat g *ᵥ s i = t i := by sorry
