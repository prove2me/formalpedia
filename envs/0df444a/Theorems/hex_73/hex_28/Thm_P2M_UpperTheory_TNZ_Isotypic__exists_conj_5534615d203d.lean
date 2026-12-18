-- Prove2me | Theorems.hex_73.hex_28.Thm_P2M_UpperTheory_TNZ_Isotypic__exists_conj_5534615d203d
-- name    : P2M_UpperTheory_TNZ_Isotypic__exists_conj_5534615d203d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T10:22:07.213457+00:00
-- url     : https://prove2.me/theorems/7328d455-0a60-5450-bb23-80b27c9e8214
-- title:
--   P2 M Upper Theory TNZ Isotypic  exists conj 5534615d203d: P2 M Upper Theory TNZ Isotypic  exists conj 5534615d203d
-- statement:
--   The P2 M Upper Theory TNZ Isotypic  exists conj 5534615d203d construction uses the P2 M Upper Theory TNZ Isotypic  exists conj 5534615d203d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L180-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/Isotypic₂.lean#L180-L182

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_80.hex_10.Def_P2M_Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Isotypic__571165af50da387d
import Theorems.hex_c5.hex_7b.Thm_Formalism_MainNotions_ExistsIdealDenominator_exists_conj
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_CompRat_Weber_exists_conj
import Theorems.hex_fc.hex_de.Thm_GlobalTheory_ConjPoly_exists_conj
import Theorems.hex_50.hex_d5.Thm_GlobalTheory_EmbThroughCompletion_exists_conj
import Theorems.hex_84.hex_e3.Thm_GlobalTheory_EmbUnitBallConj_exists_conj
import Theorems.hex_9d.hex_16.Thm_GlobalTheory_EtaConjExist_exists_conj
import Theorems.hex_b8.hex_4a.Thm_GlobalTheory_EtaProduct_exists_conj
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GLp_OneLabel_exists_conj
import Theorems.hex_5f.hex_06.Thm_GlobalTheory_LFun_IsInertChart_exists_conj
import Theorems.hex_97.hex_82.Thm_GlobalTheory_LFun_IsSplitChart_exists_conj
import Theorems.hex_a1.hex_07.Thm_GlobalTheory_LevSplit_exists_conj
import Theorems.hex_e9.hex_19.Thm_GlobalTheory_LocalConditionCount_exists_conj
import Theorems.hex_63.hex_46.Thm_GlobalTheory_LocalConjugacy_exists_conj
import Theorems.hex_26.hex_89.Thm_GlobalTheory_ThetaCoord_exists_conj
import Theorems.hex_17.hex_ff.Thm_GlobalTheory_TripleLocal_exists_conj
import Theorems.hex_03.hex_1d.Thm_GlobalTheory_UU_Weight_exists_conj
import Theorems.hex_c2.hex_85.Thm_GlobalTheory_UnRep_NormOne_exists_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial Module
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Isotypic₂
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem P2M_UpperTheory_TNZ_Isotypic__exists_conj_5534615d203d (σ : Weil h) (t : Ine (F := E) A) :
    ∃ t' : Ine (F := E) A, ineIncl h t' = σ⁻¹ * ineIncl h t * σ := by sorry

alias «UpperTheory».«TNZ».«Isotypic₂».«exists_conj» := P2M_UpperTheory_TNZ_Isotypic__exists_conj_5534615d203d
