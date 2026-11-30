-- Prove2me | Theorems.hex_c6.hex_59.Thm_Formalism_FrobeniusOrbits_SplitK_ram_ncard
-- name    : Formalism.FrobeniusOrbits.SplitK.ram_ncard
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:39:24.540799+00:00
-- url     : https://prove2.me/theorems/c65962b0-f2db-4c93-990e-3aeb64446398
-- title:
--   Split K: ram ncard
-- statement:
--   The Split K construction uses the ram ncard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/SplitK.lean#L527-L533
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/FrobeniusOrbits/FrobeniusOrbitsProofs/SplitK.lean#L527-L533

import Mathlib
import Definitions.hex_7d.hex_df.Def_Formalism_FrobeniusOrbits_Statement
import Definitions.hex_e5.hex_e2.Def_Formalism_TameInertiaTowers_CentralOrderTwo_OddEqOneOfSubOneMem
import Definitions.hex_14.hex_8b.Def_Formalism_TameInertiaTowers_CentralOrderTwo_DecompositionSubgroupIndex
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField Ideal
open scoped Pointwise
noncomputable section
open Formalism Formalism.FrobeniusOrbits Formalism.FrobeniusOrbits.SplitK
open Formalism.TwoAdicCyclotomicDecomposition
variable {L : Type} [Field L] [NumberField L] {b : L} {d : ℕ}

theorem Formalism.FrobeniusOrbits.SplitK.ram_ncard (hd : d.Prime) (hb : b ^ 2 = -(d : L)) :
    (primesOver (span {(d : ℤ)}) (𝓞 (Kd b))).ncard = 1 := by sorry
