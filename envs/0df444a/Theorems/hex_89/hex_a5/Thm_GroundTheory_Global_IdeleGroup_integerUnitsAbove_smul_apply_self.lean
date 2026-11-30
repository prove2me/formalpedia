-- Prove2me | Theorems.hex_89.hex_a5.Thm_GroundTheory_Global_IdeleGroup_integerUnitsAbove_smul_apply_self
-- name    : GroundTheory.Global.IdeleGroup.integerUnitsAbove_smul_apply_self
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:43:46.490716+00:00
-- url     : https://prove2.me/theorems/89a5989a-2af8-5f6e-ab4a-0bc3508a4e3a
-- title:
--   Idele Group: integer Units Above smul apply self
-- statement:
--   The Idele Group construction uses the integer Units Above smul apply self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleHerbrand/Places.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleGroups/SIdeleHerbrand/Places.lean#L63-L71

import Mathlib
import Definitions.hex_2b.hex_0b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Product
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Definitions.hex_a2.hex_98.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleHerbrand_Places
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum GroundTheory.GroupCoh
  AdeleBaseChange SemiLocal
open scoped Pointwise NumberField.LiesOver
noncomputable section
open GroundTheory.Global.IdeleGroup
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (v : HeightOneSpectrum (𝓞 K))

theorem GroundTheory.Global.IdeleGroup.integerUnitsAbove_smul_apply_self (w : PlacesOver L v)
    (σ : MulAction.stabilizer Gal(L/K) w.1.asIdeal)
    (z : (w : PlacesOver L v) → (w.1.adicCompletionIntegers L)ˣ) :
    ((σ : Gal(L/K)) • z) w = σ • z w := by sorry
