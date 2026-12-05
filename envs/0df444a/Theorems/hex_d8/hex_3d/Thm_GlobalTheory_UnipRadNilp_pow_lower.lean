-- Prove2me | Theorems.hex_d8.hex_3d.Thm_GlobalTheory_UnipRadNilp_pow_lower
-- name    : GlobalTheory.UnipRadNilp.pow_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:49:22.116596+00:00
-- url     : https://prove2.me/theorems/d83df26e-df76-5cb3-bbed-bb21d2c14abd
-- title:
--   Unip Rad Nilp: pow lower
-- statement:
--   The Unip Rad Nilp construction uses the pow lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlaceFlagUnipotentRadicalIsUnipotent.lean#L45-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RealPlaceFlagUnipotentRadicalIsUnipotent.lean#L45-L64

import Mathlib
import Definitions.hex_f5.hex_e5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NGClosed
import Definitions.hex_6b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFlagUnipotentRadicalIsUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnipRadNilp
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates
variable {n r : ℕ}

theorem GlobalTheory.UnipRadNilp.pow_lower (e : Fin r → Fin n → ℂ) (z : Fin n → ℂ) {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : InS e z G) (k : ℕ) : ∀ m, ∀ v ∈ spanLt e (m + k), (G - 1) ^ k *ᵥ v ∈ spanLt e m := by sorry
