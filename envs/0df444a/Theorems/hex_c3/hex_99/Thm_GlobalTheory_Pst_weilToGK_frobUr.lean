-- Prove2me | Theorems.hex_c3.hex_99.Thm_GlobalTheory_Pst_weilToGK_frobUr
-- name    : GlobalTheory.Pst.weilToGK_frobUr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:02:47.533412+00:00
-- url     : https://prove2.me/theorems/c3999113-143e-5f52-b4c8-137c04c31922
-- title:
--   Pst: weil To GK frob Ur
-- statement:
--   The Pst construction uses the weil To GK frob Ur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteDimensionalLetter.lean#L148-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteDimensionalLetter.lean#L148-L172

import Mathlib
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Definitions.hex_00.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrobeniusSemisimplification
import Definitions.hex_10.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNilpotentZpowSubOne
import Definitions.hex_23.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanMkQOneTmul
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable (Bw : LocBridge l E Ω (Dec (F := E) A) O)
variable {Bw}
variable (Bw) (h : IsPlaceOver A w)
variable {Bw h} [IsAlgClosure E Ω]

theorem GlobalTheory.Pst.weilToGK_frobUr (hj : Induces Bw) (σ : ↥(Weil h)) {a b : ℕ}
    (hσ : ActsAs A (normV w) (σ : G E Ω) a b) (c : ↥(MaximalUnramifiedExtension l)) :
    (weilToGK Bw h σ : GQ l) (((frobUr l ^ (resDeg l w * b)) c : ↥(MaximalUnramifiedExtension l)) : Om l) =
      (((frobUr l ^ (resDeg l w * a)) c : ↥(MaximalUnramifiedExtension l)) : Om l) := by sorry
