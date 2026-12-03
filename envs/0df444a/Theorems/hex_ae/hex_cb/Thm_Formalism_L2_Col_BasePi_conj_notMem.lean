-- Prove2me | Theorems.hex_ae.hex_cb.Thm_Formalism_L2_Col_BasePi_conj_notMem
-- name    : Formalism.L2.Col.BasePi.conj_notMem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T08:23:18.970311+00:00
-- url     : https://prove2.me/theorems/aecba948-e8ae-52a6-b11b-d0728058f4b7
-- title:
--   Base Pi: conj not Mem
-- statement:
--   The Base Pi construction uses the conj not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L268-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelLocT.lean#L268-L273

import Definitions.hex_18.hex_73.Def_Formalism_LocalToGlobal_Columns_RecLevelLoc
import Definitions.hex_68.hex_7f.Def_Formalism_LocalToGlobal_Columns_RecLevelLocT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn resS)
open Formalism.UG Formalism.UG.P
variable {E : Type} [Field E] [NumberField E] [StarRing E] (n : ℕ) [NeZero n] (ST : Finset (Pl E))
variable {ST} {π : 𝓞 E}

theorem Formalism.L2.Col.BasePi.conj_notMem (h : BasePi ST π) {P : Pl E} (hP : P ∈ ST) : cO E π ∉ P.asIdeal := by sorry
