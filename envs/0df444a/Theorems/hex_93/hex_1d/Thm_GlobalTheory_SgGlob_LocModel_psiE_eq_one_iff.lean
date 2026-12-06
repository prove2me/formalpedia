-- Prove2me | Theorems.hex_93.hex_1d.Thm_GlobalTheory_SgGlob_LocModel_psiE_eq_one_iff
-- name    : GlobalTheory.SgGlob.LocModel.psiE_eq_one_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:51:46.269152+00:00
-- url     : https://prove2.me/theorems/931da27e-7c0a-52d3-b08f-b4c19819e71f
-- title:
--   Loc Model: psi E eq one iff
-- statement:
--   The Loc Model construction uses the psi E eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L479-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsHaarSplit.lean#L479-L487

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_26.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIrreducible
import Definitions.hex_03.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NegOneNormFromCmFieldFiniteAdeles
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField Formalism.MainNotions.S.Loc MeasureTheory
open GlobalTheory GlobalTheory.SgGlob GlobalTheory.SgGlob.LocModel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E}
  {p : HeightOneSpectrum (𝓞 F)} (A : LocAt F E sig p)

theorem GlobalTheory.SgGlob.LocModel.psiE_eq_one_iff (y : A.Ep) : A.psiE y = 1 ↔ (haveI := A.ellPrime;
    ‖Algebra.trace ℚ_[resChar p] A.Fp (Algebra.trace A.Fp A.Ep y)‖ ≤ 1) := by sorry
