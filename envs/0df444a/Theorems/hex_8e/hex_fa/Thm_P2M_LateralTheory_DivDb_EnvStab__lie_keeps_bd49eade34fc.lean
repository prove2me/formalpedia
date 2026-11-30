-- Prove2me | Theorems.hex_8e.hex_fa.Thm_P2M_LateralTheory_DivDb_EnvStab__lie_keeps_bd49eade34fc
-- name    : P2M_LateralTheory_DivDb_EnvStab__lie_keeps_bd49eade34fc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:49:07.760356+00:00
-- url     : https://prove2.me/theorems/8efae5ff-c45c-5dbf-8e97-b56425953786
-- title:
--   P2 M Lateral Theory Div Db Env Stab  lie keeps bd49eade34fc: P2 M Lateral Theory Div Db Env Stab  lie keeps bd49eade34fc
-- statement:
--   The P2 M Lateral Theory Div Db Env Stab  lie keeps bd49eade34fc construction uses the P2 M Lateral Theory Div Db Env Stab  lie keeps bd49eade34fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L79-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CoeMulInv.lean#L79-L94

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

theorem P2M_LateralTheory_DivDb_EnvStab__lie_keeps_bd49eade34fc (hC : Chain) (ρ : Γ →* GL (Fin N) C) (W : Submodule C (Fin N → C))
    (hW : ∀ g, ∀ v ∈ W, ((ρ g : GL (Fin N) C) : Mat C N) *ᵥ v ∈ W) (Y : Mat C N) (hY : Y ∈ lie ρ)
    (v : Fin N → C) (hv : v ∈ W) : Y *ᵥ v ∈ W := by sorry

alias «LateralTheory».«DivDb».«EnvStab₂».«lie_keeps» := P2M_LateralTheory_DivDb_EnvStab__lie_keeps_bd49eade34fc
