-- Prove2me | Theorems.hex_a8.hex_18.Thm_Formalism_L2_Ker_ab_pow_conj
-- name    : Formalism.L2.Ker.ab_pow_conj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:17:38.805637+00:00
-- url     : https://prove2.me/theorems/a8180bbc-0dad-596e-8a07-012c97d7c23f
-- title:
--   Ker: ab pow conj
-- statement:
--   The Ker construction uses the ab pow conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L149-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/AbsoluteValueInertPrimes.lean#L149-L157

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

theorem Formalism.L2.Ker.ab_pow_conj (P : HeightOneSpectrum (𝓞 E)) (k : ℕ) {r : 𝓞 E} (h : r ∈ P.asIdeal ^ k) : cO E r ∈ (conjPrime₂ P).asIdeal ^ k := by sorry
