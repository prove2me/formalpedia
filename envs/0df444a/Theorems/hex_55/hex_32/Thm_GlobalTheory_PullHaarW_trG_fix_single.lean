-- Prove2me | Theorems.hex_55.hex_32.Thm_GlobalTheory_PullHaarW_trG_fix_single
-- name    : GlobalTheory.PullHaarW.trG_fix_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:44:02.695228+00:00
-- url     : https://prove2.me/theorems/5532b6c8-4277-5719-8bab-3c18944775e1
-- title:
--   Pull Haar W: tr G fix single
-- statement:
--   The Pull Haar W construction uses the tr G fix single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarMeasureBesselUnitaryEqPullbackProduct.lean#L57-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarMeasureBesselUnitaryEqPullbackProduct.lean#L57-L72

import Mathlib
import Definitions.hex_9c.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ConstC
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_ce.hex_76.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_BaseOfCore
import Definitions.hex_94.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarMeasureBesselUnitaryEqPullbackProduct
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PullHaarW
open Formalism.L2.SG.RealObj
variable {k r n : ℕ} {ε : Fin n → Bool} {Q : Matrix (Fin n) (Fin (2 * r + k + 1)) ℂ}
  {Qi : Matrix (Fin (2 * r + k + 1)) (Fin n) ℂ}

theorem GlobalTheory.PullHaarW.trG_fix_single (h1 : Qi * Q = 1) (h2 : Q * Qi = 1) (γ : Formalism.REAL.UJ ε) (i : Fin (2 * r + k + 1)) (c : ℂ)
    (w : Fin n → ℂ) (hQ : Q *ᵥ Pi.single i 1 = c • w) :
    trG Q Qi γ *ᵥ Pi.single i 1 = Pi.single i 1 ↔ Formalism.MainNotions.S.uMat γ *ᵥ w = w := by sorry
