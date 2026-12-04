-- Prove2me | Theorems.hex_c2.hex_6a.Thm_GlobalTheory_Hk3_HoweG_GramA_hform_eq_dot
-- name    : GlobalTheory.Hk3.HoweG.GramA.hform_eq_dot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:30:10.935534+00:00
-- url     : https://prove2.me/theorems/c26a211c-3ca9-5175-88db-fb012f392984
-- title:
--   Gram A: hform eq dot
-- statement:
--   The Gram A construction uses the hform eq dot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HermitianFormIntegralPreimageLattice.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HermitianFormIntegralPreimageLattice.lean#L12-L14

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_68.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalDualPairSwapHermitianAdjoint
import Definitions.hex_e1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HermitianFormIntegralPreimageLattice
import Theorems.hex_d7.hex_8e.Thm_Formalism_DivisionValues_RationalHermitianForm_hform_eq_dot
import Theorems.hex_7f.hex_6c.Thm_Formalism_UG_P_hform_eq_dot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweG GlobalTheory.Hk3.HoweG.GramA
variable {L : Type} [Field L]

theorem GlobalTheory.Hk3.HoweG.GramA.hform_eq_dot (σ : L →+* L) {n : ℕ} (J : Matrix (Fin n) (Fin n) L) (a b : Fin n → L) :
    Formalism.UG.hform σ J a b = (fun i => σ (a i)) ⬝ᵥ (J *ᵥ b) := by sorry
