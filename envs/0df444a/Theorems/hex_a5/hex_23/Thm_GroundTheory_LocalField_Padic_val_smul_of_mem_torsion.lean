-- Prove2me | Theorems.hex_a5.hex_23.Thm_GroundTheory_LocalField_Padic_val_smul_of_mem_torsion
-- name    : GroundTheory.LocalField.Padic.val_smul_of_mem_torsion
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:13:12.090803+00:00
-- url     : https://prove2.me/theorems/a52329fb-7c59-5ea6-8913-ad6b167177e8
-- title:
--   Padic: val smul of mem torsion
-- statement:
--   The Padic construction uses the val smul of mem torsion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L188-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ExplicitQp.lean#L188-L198

import Mathlib
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IntermediateField ValuativeRel
open GroundTheory GroundTheory.LocalField
open Abstract GroundTheory.LocalField.FormalGroup
open GroundTheory.LocalField.Padic
variable (p : ℕ) [hp : Fact p.Prime]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra ℚ_[p] Ω] [ValuativeExtension ℚ_[p] Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]

theorem GroundTheory.LocalField.Padic.val_smul_of_mem_torsion {n : ℕ}
    {x : IdealPoint Ω (lubinTateFormalGroup (irreducible_natCast_integer p)
      (isLubinTateSeries_multiplicativeLTPoly p))}
    (hx : x ∈ lubinTateTorsion Ω (isLubinTateSeries_multiplicativeLTPoly p) n) {a : 𝒪[ℚ_[p]]} {k : ℕ}
    (hak : (p : 𝒪[ℚ_[p]]) ^ n ∣ a - k) :
    (a • x).val = (1 + x.val) ^ k - 1 := by sorry
