-- Prove2me | Theorems.hex_9b.hex_06.Thm_Formalism_L2_Ker_mh_val_sq
-- name    : Formalism.L2.Ker.mh_val_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:06:28.269169+00:00
-- url     : https://prove2.me/theorems/9b065c92-afb4-5f23-a95a-a6ecd62aeb47
-- title:
--   Ker: mh val sq
-- statement:
--   The Ker construction uses the mh val sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HilbertNinetyNormOne.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HilbertNinetyNormOne.lean#L121-L123

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Definitions.hex_b7.hex_86.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HilbertNinetyNormOne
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
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Ker.mh_val_sq {b : 𝓞 E} (h : b ∈ P.asIdeal ^ 2) : P.valuation E (b : E) ≤ WithZero.exp (-2 : ℤ) := by sorry
