-- Prove2me | Theorems.hex_7c.hex_28.Thm_GlobalTheory_Published_JacquetShalikaModel_bound_fails_absPow
-- name    : GlobalTheory.Published.JacquetShalikaModel.bound_fails_absPow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:58:20.8989+00:00
-- url     : https://prove2.me/theorems/7c281ae3-5b89-585f-85f6-eb8970050713
-- title:
--   Jacquet Shalika Model: bound fails abs Pow
-- statement:
--   The Jacquet Shalika Model construction uses the bound fails abs Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsUnitaryAbsPow.lean#L56-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsUnitaryAbsPow.lean#L56-L64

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

theorem GlobalTheory.Published.JacquetShalikaModel.bound_fails_absPow (w : HeightOneSpectrum (𝓞 E)) :
    ∃ B, (CG.ofChar (absPow E (1 / 2))).HasSat w B ∧
      ¬ ∀ α ∈ B, (Ideal.absNorm w.asIdeal : ℝ) ^ (-(1 / 2) : ℝ) < ‖(α : ℂ)‖ := by sorry
