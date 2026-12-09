-- Prove2me | Theorems.hex_83.hex_5a.Thm_Formalism_L2_Ker_mh_val_unif
-- name    : Formalism.L2.Ker.mh_val_unif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T17:41:52.056415+00:00
-- url     : https://prove2.me/theorems/835a0a17-8488-55c1-b778-03685b7098d0
-- title:
--   Ker: mh val unif
-- statement:
--   The Ker construction uses the mh val unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HilbertNinetyNormOne.lean#L125-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HilbertNinetyNormOne.lean#L125-L140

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

theorem Formalism.L2.Ker.mh_val_unif {b : 𝓞 E} (h1 : b ∈ P.asIdeal) (h2 : b ∉ P.asIdeal ^ 2) : P.valuation E (b : E) = WithZero.exp (-1 : ℤ) := by sorry
