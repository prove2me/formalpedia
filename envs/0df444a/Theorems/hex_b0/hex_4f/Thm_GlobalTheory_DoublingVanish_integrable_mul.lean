-- Prove2me | Theorems.hex_b0.hex_4f.Thm_GlobalTheory_DoublingVanish_integrable_mul
-- name    : GlobalTheory.DoublingVanish.integrable_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:05:02.235249+00:00
-- url     : https://prove2.me/theorems/b04f281a-bb1e-4b18-97b9-452d1b278886
-- title:
--   Doubling Vanish: integrable mul
-- statement:
--   The Doubling Vanish construction uses the integrable mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoublingCoefficientsVanishOfOneVanishes.lean#L75-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DoublingCoefficientsVanishOfOneVanishes.lean#L75-L85

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoublingCoefficientsVanishOfOneVanishes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MeasureTheory
open GlobalTheory GlobalTheory.DoublingVanish
variable {p q : ℕ} {T : GrpData p q}

theorem GlobalTheory.DoublingVanish.integrable_mul (σ : URep T) (a b : σ.H) {f : T.G → ℂ} (hf : Integrable f T.haar) :
    Integrable (fun g => inner ℂ a (σ.π g b) * star (f g)) T.haar := by sorry
