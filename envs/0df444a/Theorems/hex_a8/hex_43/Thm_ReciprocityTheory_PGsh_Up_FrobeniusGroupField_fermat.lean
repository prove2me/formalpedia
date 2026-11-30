-- Prove2me | Theorems.hex_a8.hex_43.Thm_ReciprocityTheory_PGsh_Up_FrobeniusGroupField_fermat
-- name    : ReciprocityTheory.PGsh.Up.FrobeniusGroupField.fermat
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:16:34.678881+00:00
-- url     : https://prove2.me/theorems/a8430397-8041-4ea3-8bb0-517cfde6375f
-- title:
--   Frobenius Group Field: fermat
-- statement:
--   The Frobenius Group Field construction uses the fermat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/EigPowEqOne.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/EigPowEqOne.lean#L42-L55

import Definitions.hex_e9.hex_16.Def_ReciprocityTheory_DualLattices_IsUnitOfNotMem
import Definitions.hex_df.hex_6c.Def_ReciprocityTheory_DualLattices_EigPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Up.FrobeniusGroupField
variable {C : Type} [Field C] {v : Valuation C NNReal} {R : Type} [CommRing R] [Algebra R C]

theorem ReciprocityTheory.PGsh.Up.FrobeniusGroupField.fermat (p : ℕ) [Fact p.Prime] (hv : v.Integers R) (hpv : v (algebraMap R C (p : R)) < 1)
    [Algebra ℤ_[p] R] (z : ℤ_[p]) :
    res hv (algebraMap ℤ_[p] R z) ^ p = res hv (algebraMap ℤ_[p] R z) := by sorry
