-- Prove2me | Theorems.hex_9a.hex_52.Thm_Formalism_L2_Col_torsionScalar_apply
-- name    : Formalism.L2.Col.torsionScalar_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:49:18.602007+00:00
-- url     : https://prove2.me/theorems/9a52909f-b0a7-521f-8266-2c42b2e19cdb
-- title:
--   Col: torsion Scalar apply
-- statement:
--   The Col construction uses the torsion Scalar apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L564-L566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/InvariantSubspaceNonzeroXOfRegular.lean#L564-L566

import Mathlib
import Definitions.hex_ba.hex_1d.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceCoordsX
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_26.hex_72.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PDetAll
import Definitions.hex_45.hex_cc.Def_Formalism_LocalToGlobal_Columns_InvariantSubspaceNonzeroXOfRegular
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.DivisionValues
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem Formalism.L2.Col.torsionScalar_apply (hconj : ∀ (φ : E →+* ℂ) (x : E), φ (star x) = starRingEnd ℂ (φ x)) (n : ℕ)
    (ζ : NumberField.Units.torsion E) (x : Sp E n) :
    (v0sc hconj n ζ).1 x = algebraMap (𝓞 E) E ((ζ : (𝓞 E)ˣ) : 𝓞 E) • x := by sorry
