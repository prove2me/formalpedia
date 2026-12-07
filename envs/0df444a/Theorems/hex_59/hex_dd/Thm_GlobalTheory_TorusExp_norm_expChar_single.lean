-- Prove2me | Theorems.hex_59.hex_dd.Thm_GlobalTheory_TorusExp_norm_expChar_single
-- name    : GlobalTheory.TorusExp.norm_expChar_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T19:12:15.697647+00:00
-- url     : https://prove2.me/theorems/59dd12c1-d6f3-590d-ad69-51177de150af
-- title:
--   Torus Exp: norm exp Char single
-- statement:
--   The Torus Exp construction uses the norm exp Char single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormExpCharacterSingle.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormExpCharacterSingle.lean#L19-L26

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_f3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExpCharacterSingle
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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

theorem GlobalTheory.TorusExp.norm_expChar_single {F : Type} [Field F] [NumberField F] {n r : ℕ} (s : Fin r → ℂ) (k : Fin r) (c : ℝ) :
    ‖expChar F n s (Pi.single k c)‖ = Real.exp (2 * Module.finrank ℚ F * c * ((s k).re - (negRho n r k).re)) := by sorry
