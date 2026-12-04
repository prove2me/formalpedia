-- Prove2me | Theorems.hex_8e.hex_56.Thm_GlobalTheory_Proof_levelCharacter_stepZero_typePrime_symLevelFrameEntry_superdiag_second_block
-- name    : GlobalTheory.Proof.levelCharacter_stepZero_typePrime.symLevelFrameEntry_superdiag_second_block
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:22:42.232887+00:00
-- url     : https://prove2.me/theorems/8e561652-fbf1-509f-ba6d-f7b5dee0990d
-- title:
--   level Character step Zero type Prime: sym Level Frame Entry superdiag second block
-- statement:
--   The level Character step Zero type Prime construction uses the sym Level Frame Entry superdiag second block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelCharacterStepZeroTypePrime.lean#L46-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LevelCharacterStepZeroTypePrime.lean#L46-L63

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_fd.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterStepZeroTypePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.levelCharacter_stepZero_typePrime
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
variable {E : Type} [Field E]

theorem GlobalTheory.Proof.levelCharacter_stepZero_typePrime.symLevelFrameEntry_superdiag_second_block (q : ℕ) {k n c i : ℕ} (hi : i + 1 < c) (x : HomE E (n + c) (n + c)) :
    LocE.entB q k c n c n (fun i => i + 1) (fun i => i + 1) x (k + i) (k + i + 1) =
      (q : E) * Loc.atN (x (Loc.eN E (n + c) (n + i + 1))) (n + i) := by sorry
