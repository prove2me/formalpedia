-- Prove2me | Theorems.hex_90.hex_70.Thm_P2M_Formalism_L2_Ker_ab_one_star__f7caf5353f6e
-- name    : P2M_Formalism_L2_Ker_ab_one_star__f7caf5353f6e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:30.196586+00:00
-- url     : https://prove2.me/theorems/9070834f-2681-5f04-8371-ff32f145a930
-- title:
--   P2 M Formalism L2 Ker ab one star  f7caf5353f6e: P2 M Formalism L2 Ker ab one star  f7caf5353f6e
-- statement:
--   The P2 M Formalism L2 Ker ab one star  f7caf5353f6e construction uses the P2 M Formalism L2 Ker ab one star  f7caf5353f6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L185-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L185-L187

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
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem P2M_Formalism_L2_Ker_ab_one_star__f7caf5353f6e {P : HeightOneSpectrum (𝓞 E)} {a : E} (h : OneAt (conjPrime₂ P) a) : OneAt P (star a) := by sorry

alias «Formalism».«L2».«Ker».«ab_one_star'» := P2M_Formalism_L2_Ker_ab_one_star__f7caf5353f6e
