-- Prove2me | Theorems.hex_78.hex_22.Thm_GlobalTheory_IntSepElement_exists_sep_discr
-- name    : GlobalTheory.IntSepElement.exists_sep_discr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:13:37.841871+00:00
-- url     : https://prove2.me/theorems/782248c8-77b0-5981-bc1d-5b043e211682
-- title:
--   Int Sep Element: exists sep discr
-- statement:
--   The Int Sep Element construction uses the exists sep discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSepDiscr.lean#L76-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsSepDiscr.lean#L76-L114

import Mathlib
import Definitions.hex_1b.hex_c5.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeIntCut
import Definitions.hex_8b.hex_01.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndFrFix
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_2e.hex_e3.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrTanDirAlg
import Definitions.hex_51.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsSepDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open GlobalTheory GlobalTheory.IntSepElement
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.IntSepElement.exists_sep_discr :
    ∃ x y : Module.Free.ChooseBasisIndex ℤ (𝓞 E) → 𝓞 E, ∑ i, x i * y i = ((discr E : ℤ) : 𝓞 E) ∧
      ∀ a : 𝓞 E, (∑ i, (a * x i) ⊗ₜ[ℤ] y i : 𝓞 E ⊗[ℤ] 𝓞 E) = ∑ i, x i ⊗ₜ[ℤ] (a * y i) := by sorry
