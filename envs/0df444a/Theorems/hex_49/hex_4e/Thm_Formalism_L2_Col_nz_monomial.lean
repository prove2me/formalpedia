-- Prove2me | Theorems.hex_49.hex_4e.Thm_Formalism_L2_Col_nz_monomial
-- name    : Formalism.L2.Col.nz_monomial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T16:44:00.150493+00:00
-- url     : https://prove2.me/theorems/494e96fd-4219-53e0-b5b5-ebe517a7d8bd
-- title:
--   Col: nz monomial
-- statement:
--   The Col construction uses the nz monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L281-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RowFormsNZs.lean#L281-L314

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_90.hex_87.Def_Formalism_LocalToGlobal_Columns_RowFormsNZp
import Definitions.hex_6a.hex_58.Def_Formalism_LocalToGlobal_Columns_RowFormsNZa
import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_Columns_RowFormsNZs
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem Formalism.L2.Col.nz_monomial (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x))
    (G : Matrix (Fin n) (Fin n) (𝓞 E))
    (hU : ∀ j k, ∑ i, star (algebraMap (𝓞 E) E (G i j)) * algebraMap (𝓞 E) E (G i k) = if j = k then 1 else 0) :
    ∃ s : Equiv.Perm (Fin n), (∀ j, star ((G (s j) j : 𝓞 E) : E) * ((G (s j) j : 𝓞 E) : E) = 1) ∧
      ∀ i j, i ≠ s j → G i j = 0 := by sorry
