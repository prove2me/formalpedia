-- Prove2me | Theorems.hex_49.hex_1e.Thm_Formalism_MainNotions_N_blockRep_coe
-- name    : Formalism.MainNotions.N.blockRep_coe
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:35:06.340558+00:00
-- url     : https://prove2.me/theorems/491e3aaa-2a57-4d47-b6e2-ebcb9608381f
-- title:
--   N: block Rep coe
-- statement:
--   The N construction uses the block Rep coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLin.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/BaseLin.lean#L77-L79

import Mathlib
import Definitions.hex_ae.hex_d2.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Matrix
variable {Γ k : Type} [Group Γ] [Field k] {a b : ℕ}

theorem Formalism.MainNotions.N.blockRep_coe (ρ : Γ →* GL (Fin a) k) (ρ' : Γ →* GL (Fin b) k) (g : Γ) :
    ((blockRep ρ ρ' g : GL _ _) : Matrix (Fin (a + b)) (Fin (a + b)) k) =
      blockHom k a b ((ρ g : Matrix (Fin a) (Fin a) k), (ρ' g : Matrix (Fin b) (Fin b) k)) := by sorry
