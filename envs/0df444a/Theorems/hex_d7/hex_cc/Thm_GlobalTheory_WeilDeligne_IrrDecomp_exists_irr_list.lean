-- Prove2me | Theorems.hex_d7.hex_cc.Thm_GlobalTheory_WeilDeligne_IrrDecomp_exists_irr_list
-- name    : GlobalTheory.WeilDeligne.IrrDecomp.exists_irr_list
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:10:51.958064+00:00
-- url     : https://prove2.me/theorems/d7ccc740-ae65-5e9a-b947-5594ca3222e7
-- title:
--   Irr Decomp: exists irr list
-- statement:
--   The Irr Decomp construction uses the exists irr list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonodromyFreeSumIrreducibles.lean#L45-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MonodromyFreeSumIrreducibles.lean#L45-L98

import Mathlib
import Definitions.hex_62.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictHomApply
import Definitions.hex_36.hex_f0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LocalLanglandsGL_80fadadd04823059
import Definitions.hex_72.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStableIsCompl
import Definitions.hex_ee.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonodromyFreeSumIrreducibles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.PrimDecomp
  GlobalTheory.LocLanglands Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.IrrDecomp
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem GlobalTheory.WeilDeligne.IrrDecomp.exists_irr_list (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (a : WDRep h V), finrank ℂ V = n → a.N = 0 →
    ∃ L : List (WD h), (∀ z ∈ L, IsIrrWD z) ∧ WD.mk a = sumList L := by sorry
