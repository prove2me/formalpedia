-- Prove2me | Theorems.hex_a0.hex_d0.Thm_GlobalTheory_FinGL_Mir_dm_congr
-- name    : GlobalTheory.FinGL.Mir.dm_congr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:14:27.282564+00:00
-- url     : https://prove2.me/theorems/a0d09a2a-ace4-57d0-a732-429dd6abca51
-- title:
--   Mir: dm congr
-- statement:
--   The Mir construction uses the dm congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L374-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankMirabolicWhittakerEigenspace.lean#L374-L378

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ} {P : Subgroup (GL (Fin n) F)} {V : Type} [AddCommGroup V] [Module ℂ V]
variable (π : Representation ℂ P V) {ψ : AddChar F ℂ}
omit [Fintype F]

theorem GlobalTheory.FinGL.Mir.dm_congr {H H' : Subgroup (GL (Fin n) F)} {f f' : GL (Fin n) F → F} (h : ∀ u, u ∈ H ↔ u ∈ H')
    (hf : ∀ u ∈ H, f u = f' u) : dm π ψ H f = dm π ψ H' f' := by sorry
