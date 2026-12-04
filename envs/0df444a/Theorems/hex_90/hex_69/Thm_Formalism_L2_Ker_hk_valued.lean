-- Prove2me | Theorems.hex_90.hex_69.Thm_Formalism_L2_Ker_hk_valued
-- name    : Formalism.L2.Ker.hk_valued
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:35:14.427621+00:00
-- url     : https://prove2.me/theorems/906953bf-cc1a-57d9-9195-ed80de4bc5f6
-- title:
--   Ker: hk valued
-- statement:
--   The Ker construction uses the hk valued property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HeckeCharacterCompatibleSystem.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/LocalProductMeasures/HeckeCharacterCompatibleSystem.lean#L31-L33

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_d3.hex_84.Def_Formalism_LocalToGlobal_UnitaryNorms_CharProd
import Definitions.hex_f1.hex_59.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_HeckeCharacterCompatibleSystem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.L2.Col Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E]

theorem Formalism.L2.Ker.hk_valued (P : HeightOneSpectrum (𝓞 E)) (a : Eˣ) :
    Valued.v ((atFin P a : (P.adicCompletion E)ˣ) : P.adicCompletion E) = P.valuation E (a : E) := by sorry
