-- Prove2me | Theorems.hex_a5.hex_80.Thm_GlobalTheory_TorusExp_modulus_exp_eq
-- name    : GlobalTheory.TorusExp.modulus_exp_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:12:05.862559+00:00
-- url     : https://prove2.me/theorems/a580314b-43f4-5084-a337-a699ded29aa4
-- title:
--   Torus Exp: modulus exp eq
-- statement:
--   The Torus Exp construction uses the modulus exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormExpCharacterSingle.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormExpCharacterSingle.lean#L9-L17

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExpCharacterSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
open GlobalTheory GlobalTheory.TorusExp

theorem GlobalTheory.TorusExp.modulus_exp_eq {F : Type} [Field F] [NumberField F] {n r : ℕ} (v : Fin r → ℝ) :
    (modulus F n fun i => Real.exp (v i)) =
      Real.exp (-(2 * Module.finrank ℚ F * ∑ i : Fin r, (i.val - (n - 1) / 2 : ℝ) * v i)) ^ 2 := by sorry
