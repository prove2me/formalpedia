-- Prove2me | Theorems.hex_6d.hex_a7.Thm_Formalism_L2_Ker_mh_det_norm
-- name    : Formalism.L2.Ker.mh_det_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:03:50.980004+00:00
-- url     : https://prove2.me/theorems/6da7f8b4-0085-5e9a-8447-8556362b4679
-- title:
--   Ker: mh det norm
-- statement:
--   The Ker construction uses the mh det norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HilbertNinetyNormOne.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HilbertNinetyNormOne.lean#L17-L37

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Ker.mh_det_norm (γ : UF E n) : ((LinearEquiv.det γ.1 : Eˣ) : E) * star ((LinearEquiv.det γ.1 : Eˣ) : E) = 1 := by sorry
