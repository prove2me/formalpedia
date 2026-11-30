-- Prove2me | Theorems.hex_93.hex_3b.Thm_Formalism_L2_Col_mti_dualWeyl_of_map
-- name    : Formalism.L2.Col.mti_dualWeyl_of_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:14:16.147338+00:00
-- url     : https://prove2.me/theorems/933bab1c-5494-532f-9e96-c8c17aa90203
-- title:
--   Col: mti dual Weyl of map
-- statement:
--   The Col construction uses the mti dual Weyl of map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L56-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/MtIsoVal.lean#L56-L71

import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_17.hex_da.Def_Formalism_LocalToGlobal_Columns_MtIsoVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open Formalism Formalism.L2 Formalism.L2.Col
variable {K K' : Type} [Field K] [Field K'] (s : K →+* K') {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Col.mti_dualWeyl_of_map {r m : ℕ} (ν : Fin m → ℕ) {P : MvPolynomial (Fin r × Fin m) K}
    (hP : map s P ∈ Formalism.GradedWeylDivisibility.dualWeyl K' r m ν) : P ∈ Formalism.GradedWeylDivisibility.dualWeyl K r m ν := by sorry
