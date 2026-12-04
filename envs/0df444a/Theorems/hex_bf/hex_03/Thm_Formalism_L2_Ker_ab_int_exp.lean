-- Prove2me | Theorems.hex_bf.hex_03.Thm_Formalism_L2_Ker_ab_int_exp
-- name    : Formalism.L2.Ker.ab_int_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:24:15.015281+00:00
-- url     : https://prove2.me/theorems/bf0347e0-3d87-5647-9e4a-9641b7b1cd56
-- title:
--   Ker: ab int exp
-- statement:
--   The Ker construction uses the ab int exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L55-L56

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
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Ker.ab_int_exp (P : HeightOneSpectrum (𝓞 E)) {r : 𝓞 E} (hr : r ≠ 0) : ∃ k : ℕ, P.intValuation r = WithZero.exp (-(k : ℤ)) := by sorry
