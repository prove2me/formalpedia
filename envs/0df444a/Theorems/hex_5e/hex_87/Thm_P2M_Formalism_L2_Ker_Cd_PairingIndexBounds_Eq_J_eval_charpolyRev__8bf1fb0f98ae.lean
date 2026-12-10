-- Prove2me | Theorems.hex_5e.hex_87.Thm_P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_eval_charpolyRev__8bf1fb0f98ae
-- name    : P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_eval_charpolyRev__8bf1fb0f98ae
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T14:04:29.709529+00:00
-- url     : https://prove2.me/theorems/5e877be4-1e63-578b-b555-7579be5834c9
-- title:
--   P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq J eval charpoly Rev  8bf1fb0f98ae: P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq J eval charpoly Rev  8bf1fb0f98ae
-- statement:
--   The P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq J eval charpoly Rev  8bf1fb0f98ae construction uses the P2 M Formalism L2 Ker Cd Pairing Index Bounds Eq J eval charpoly Rev  8bf1fb0f98ae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/JNormOne.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/ColumnData/ColumnDataEquations/JNormOne.lean#L74-L80

import Definitions.hex_0c.hex_20.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MemSmulLat
import Definitions.hex_f9.hex_22.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_JNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Polynomial
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.J
open Formalism.L2.PairingIndexBounds.Eq.J Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
variable {E : Type} [Field E] [CharZero E] [StarRing E]

theorem P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_eval_charpolyRev__8bf1fb0f98ae {n : ℕ} (M : Matrix (Fin n) (Fin n) E) (z : E) :
    M.charpolyRev.eval z = (1 - z • M).det := by sorry

alias «Formalism».«L2».«Ker».«Cd».«PairingIndexBounds».«Eq».«J».«eval_charpolyRev'» := P2M_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_J_eval_charpolyRev__8bf1fb0f98ae
