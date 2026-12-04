-- Prove2me | Theorems.hex_58.hex_87.Thm_GlobalTheory_Published_JacquetShalikaModel_hyp_fails
-- name    : GlobalTheory.Published.JacquetShalikaModel.hyp_fails
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:21.097166+00:00
-- url     : https://prove2.me/theorems/58873c99-19b8-5656-8bb7-6af95f0796d1
-- title:
--   Jacquet Shalika Model: hyp fails
-- statement:
--   The Jacquet Shalika Model construction uses the hyp fails property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsUnitaryAbsPow.lean#L85-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsUnitaryAbsPow.lean#L85-L96

import Mathlib
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_72.hex_67.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsUnitaryAbsPow_0c90422010a3e15b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.LFun GlobalTheory.CuspRep GlobalTheory.HeckeGal.Model
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.JacquetShalikaModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.Published.JacquetShalikaModel.hyp_fails : ¬ ∀ᶠ w : HeightOneSpectrum (𝓞 E) in Filter.cofinite,
    ∃ B, (CG.ofChar (1 : HChar E)).HasSat w B ∧ (CG.ofChar (absPow E 1)).HasSat w B := by sorry
