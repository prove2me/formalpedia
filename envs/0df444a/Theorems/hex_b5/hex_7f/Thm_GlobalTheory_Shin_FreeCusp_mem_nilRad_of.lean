-- Prove2me | Theorems.hex_b5.hex_7f.Thm_GlobalTheory_Shin_FreeCusp_mem_nilRad_of
-- name    : GlobalTheory.Shin.FreeCusp.mem_nilRad_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:09:25.026344+00:00
-- url     : https://prove2.me/theorems/b57fbf02-9373-46d9-8d9b-116dc0a88b47
-- title:
--   Free Cusp: mem nil Rad of
-- statement:
--   The Free Cusp construction uses the mem nil Rad of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperplaneFixerSumVanishesCuspidalCharacterGLFin.lean#L94-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperplaneFixerSumVanishesCuspidalCharacterGLFin.lean#L94-L108

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_a1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperplaneFixerSumVanishesCuspidalCharacterGLFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.FreeCusp
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.FreeCusp.mem_nilRad_of {m : ℕ} (l : Fin m) (M : Matrix (Fin m) (Fin m) F)
    (h1 : ∀ i j, j ≠ l → M i j = 0) (h2 : M l l = 0) : Matrix.toLin' M ∈ nilRad (hyp l) := by sorry
