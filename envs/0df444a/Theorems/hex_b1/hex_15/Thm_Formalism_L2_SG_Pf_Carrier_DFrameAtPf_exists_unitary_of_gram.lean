-- Prove2me | Theorems.hex_b1.hex_15.Thm_Formalism_L2_SG_Pf_Carrier_DFrameAtPf_exists_unitary_of_gram
-- name    : Formalism.L2.SG.Pf.Carrier.DFrameAtPf.exists_unitary_of_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:35:24.727618+00:00
-- url     : https://prove2.me/theorems/b11588ee-12ff-5179-8571-98523655c9af
-- title:
--   DFrame At Pf: exists unitary of gram
-- statement:
--   The DFrame At Pf construction uses the exists unitary of gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfA.lean#L12-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/DFrameAtPfA.lean#L12-L71

import Mathlib
import Definitions.hex_42.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPfD
import Definitions.hex_15.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DFrameAtPfA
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.DFrameAtPf
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut.PtRepPf

theorem Formalism.L2.SG.Pf.Carrier.DFrameAtPf.exists_unitary_of_gram {k : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (α β : M →ₗ[ℂ] (Fin k → ℂ)) (h : ∀ p q, star (α p) ⬝ᵥ α q = star (β p) ⬝ᵥ β q) :
    ∃ ψ ∈ Matrix.unitaryGroup (Fin k) ℂ, ∀ p, ψ *ᵥ α p = β p := by sorry
