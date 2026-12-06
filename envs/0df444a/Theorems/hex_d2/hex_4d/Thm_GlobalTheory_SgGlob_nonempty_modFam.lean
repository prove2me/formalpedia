-- Prove2me | Theorems.hex_d2.hex_4d.Thm_GlobalTheory_SgGlob_nonempty_modFam
-- name    : GlobalTheory.SgGlob.nonempty_modFam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:52:18.022215+00:00
-- url     : https://prove2.me/theorems/d24dd49a-95e8-57e7-b483-c43dff871c36
-- title:
--   Sg Glob: nonempty mod Fam
-- statement:
--   The Sg Glob construction uses the nonempty mod Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/FractionFieldToGenericStalkAlgebraMapEq.lean#L43-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/FractionFieldToGenericStalkAlgebraMapEq.lean#L43-L67

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
open GlobalTheory GlobalTheory.SgGlob

theorem GlobalTheory.SgGlob.nonempty_modFam {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (hc : Formalism.BasicNotions.CMData F E) {g₁ g₂ : ℕ} (h₁ : g₁.Prime) (h₂ : g₂.Prime) (hne : g₁ ≠ g₂)
    (s₁ : ((Ideal.span {(g₁ : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E)
    (s₂ : ((Ideal.span {(g₂ : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E) :
    Nonempty (ModFam F E hc.sig g₁ g₂) := by sorry
