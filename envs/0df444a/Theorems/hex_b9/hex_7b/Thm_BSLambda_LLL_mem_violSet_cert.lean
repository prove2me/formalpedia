-- Prove2me | Theorems.hex_b9.hex_7b.Thm_BSLambda_LLL_mem_violSet_cert
-- name    : BSLambda.LLL.mem_violSet_cert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T01:06:21.717862+00:00
-- url     : https://prove2.me/theorems/b97bf072-5086-428d-bec3-38f3134da583
-- title:
--   LLL: mem viol Set cert
-- statement:
--   The literals of `P_i` violated by `x`, spelled out: either a coordinate of the owner
--   block `B_i` where `x` is `0`, or the gate coordinate of an outgoing arc where `x` is `1`.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BlockSpectralSensitivity/LLL/Obstruction.lean#L238-L256
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/BlockSpectralSensitivity/LLL/Obstruction.lean#L238-L256

module
public import Definitions.hex_6b.hex_95.Def_LeanPool_BlockSpectralSensitivity_LLL_Asymmetric
public import Definitions.hex_3a.hex_ec.Def_LeanPool_BlockSpectralSensitivity_Construction_Basic
public import Definitions.hex_e0.hex_50.Def_LeanPool_BlockSpectralSensitivity_Numerics_Binomial
public import Definitions.hex_ed.hex_c3.Def_LeanPool_BlockSpectralSensitivity_LLL_Obstruction
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.LLL
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r : ℕ}

theorem BSLambda.LLL.mem_violSet_cert {Arc : ι → ι → Bool} {γ : ι → ι → Fin r} {i : ι}
    {x : Input (Construction.Coord ι r)} {v : Construction.Coord ι r} :
    v ∈ (Construction.cert Arc γ i).violSet x ↔
      (v.1 = i ∧ x v = false) ∨
        (v.1 ≠ i ∧ Arc i v.1 = true ∧ v.2 = γ i v.1 ∧ x v = true) := by sorry
