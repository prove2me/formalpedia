-- Prove2me | Theorems.hex_cd.hex_60.Thm_P2M_GlobalTheory_SgGlob_ModFam_inv_sub_inv_mem_La__3424a21aa1df
-- name    : P2M_GlobalTheory_SgGlob_ModFam_inv_sub_inv_mem_La__3424a21aa1df
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:18:57.942906+00:00
-- url     : https://prove2.me/theorems/cd60e828-627d-5d4c-ac5d-dd93cc98be43
-- title:
--   P2 M Global Theory Sg Glob Mod Fam inv sub inv mem La  3424a21aa1df: P2 M Global Theory Sg Glob Mod Fam inv sub inv mem La  3424a21aa1df
-- statement:
--   The P2 M Global Theory Sg Glob Mod Fam inv sub inv mem La  3424a21aa1df construction uses the P2 M Global Theory Sg Glob Mod Fam inv sub inv mem La  3424a21aa1df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/FractionFieldToGenericStalkAlgebraMapEq.lean#L334-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/FractionFieldToGenericStalkAlgebraMapEq.lean#L334-L337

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
open GlobalTheory.SgGlob.ModFam
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E} {g₁ g₂ : ℕ} (X : ModFam F E sig g₁ g₂)

theorem P2M_GlobalTheory_SgGlob_ModFam_inv_sub_inv_mem_La__3424a21aa1df (ν : ℤ) (s : ℕ) (t t' : Eˣ) : (t : E)⁻¹ - (t' : E)⁻¹ ∈ X.La' ν s ↔
    ∀ p, (((X.tmodU ν s p t)⁻¹ : (X.A p).Epˣ) : (X.A p).Ep) - (((X.tmodU ν s p t')⁻¹ : (X.A p).Epˣ) : (X.A p).Ep)
      ∈ (X.M p).R := by sorry

alias «GlobalTheory».«SgGlob».«ModFam».«inv_sub_inv_mem_La'» := P2M_GlobalTheory_SgGlob_ModFam_inv_sub_inv_mem_La__3424a21aa1df
