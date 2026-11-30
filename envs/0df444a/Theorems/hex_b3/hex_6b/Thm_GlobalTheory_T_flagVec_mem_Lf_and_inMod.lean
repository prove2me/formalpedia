-- Prove2me | Theorems.hex_b3.hex_6b.Thm_GlobalTheory_T_flagVec_mem_Lf_and_inMod
-- name    : GlobalTheory.T.flagVec_mem_Lf_and_inMod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:06:38.555264+00:00
-- url     : https://prove2.me/theorems/b36b07ca-c747-5752-9d47-16d12022aace
-- title:
--   T: flag Vec mem Lf and in Mod
-- statement:
--   The T construction uses the flag Vec mem Lf and in Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagVecMemAndSpanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FlagVecMemAndSpanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_70.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagVecMemAndSpan
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_66.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagVecMemAndSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.DIV GlobalTheory.FlagBasis
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flagVec_mem_Lf_and_inMod : ∀ (I : AutInst) (g : ℕ) {ρ k : ℕ} (e0 f0 : Fin ρ → VA I) (z0 : VA I) (bw bwd : Fin k → VA I) (ew : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F), IsRefFrame I g e0 f0 z0 bw bwd ew → I.n = 2 * ρ + k + 1 → (∀ j, flagVec e0 f0 z0 bw bwd j ∈ I.Lf) ∧ ∀ y ∈ I.Lf, InMod I g (Set.range fun j : Fin I.n => flagVec e0 f0 z0 bw bwd j.val) y := by sorry
