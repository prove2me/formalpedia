-- Prove2me | Theorems.hex_d7.hex_33.Thm_P2M_LateralTheory_DivDb_EnvStab__mem_img_00b31aa151fa
-- name    : P2M_LateralTheory_DivDb_EnvStab__mem_img_00b31aa151fa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:49:06.612413+00:00
-- url     : https://prove2.me/theorems/d733dd4e-ab18-5779-9b2d-2cb4aefffb0e
-- title:
--   P2 M Lateral Theory Div Db Env Stab  mem img 00b31aa151fa: P2 M Lateral Theory Div Db Env Stab  mem img 00b31aa151fa
-- statement:
--   The P2 M Lateral Theory Div Db Env Stab  mem img 00b31aa151fa construction uses the P2 M Lateral Theory Div Db Env Stab  mem img 00b31aa151fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L13-L15

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_c8.hex_75.Def_Development_EtaleCohomology_DivisorCycles_CoeMulInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.EnvStab₂
open LateralTheory.DivDb
variable {Γ C : Type} [Group Γ] [Field C] {N : ℕ}

theorem P2M_LateralTheory_DivDb_EnvStab__mem_img_00b31aa151fa (ρ : Γ →* GL (Fin N) C) (h : Γ) : ((ρ h : GL (Fin N) C) : Mat C N) ∈ (img ρ ⊤ : Set (Mat C N)) := by sorry

alias «LateralTheory».«DivDb».«EnvStab₂».«mem_img» := P2M_LateralTheory_DivDb_EnvStab__mem_img_00b31aa151fa
