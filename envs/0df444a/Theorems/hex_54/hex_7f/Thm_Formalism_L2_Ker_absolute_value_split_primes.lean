-- Prove2me | Theorems.hex_54.hex_7f.Thm_Formalism_L2_Ker_absolute_value_split_primes
-- name    : Formalism.L2.Ker.absolute_value_split_primes
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:17:44.215698+00:00
-- url     : https://prove2.me/theorems/547f7be9-2f88-55ed-8581-69bc64c1402d
-- title:
--   Ker: absolute value split primes
-- statement:
--   The Ker construction uses the absolute value split primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L248-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L248-L305

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_89.hex_37.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_AbsoluteValueInertPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col

theorem Formalism.L2.Ker.absolute_value_split_primes : AbsSplit := by sorry
