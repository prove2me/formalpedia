-- Prove2me | Theorems.hex_ba.hex_ed.Thm_GlobalTheory_SgGlob_ModFam_KtopLoc_ptMod_last_one
-- name    : GlobalTheory.SgGlob.ModFam.KtopLoc_ptMod_last_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:52:20.886554+00:00
-- url     : https://prove2.me/theorems/baed05c2-752e-5662-94a8-cf27de6e6801
-- title:
--   Mod Fam: Ktop Loc pt Mod last one
-- statement:
--   The Mod Fam construction uses the Ktop Loc pt Mod last one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/FractionFieldToGenericStalkAlgebraMapEq.lean#L359-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/FractionFieldToGenericStalkAlgebraMapEq.lean#L359-L370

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

theorem GlobalTheory.SgGlob.ModFam.KtopLoc_ptMod_last_one (r : ℕ) (p : HeightOneSpectrum (𝓞 F)) (τ : (X.A p).Ep) {w w' : Pt E (r + 1)}
    {h h' : Pt E r} {t t' : Eˣ} (hw : w.blocks = h.blocks ++ [(t, 1)]) (hw' : w'.blocks = h'.blocks ++ [(t', 1)]) :
    KtopLoc (X.M p) τ (X.ptMod r p w) (X.ptMod r p w') =
      if t = t' then (X.M p).CuspSpanExtension (X.tmod (nu r r 1) 1 p t - τ) (X.ptMod r p h) (X.ptMod r p h') else 0 := by sorry
