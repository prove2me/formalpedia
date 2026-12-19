-- Prove2me | Theorems.hex_97.hex_d1.Thm_UpperTheory_finiteAdelicUnitary_mem_nhds_one_of_trivial_at_places
-- name    : UpperTheory.finiteAdelicUnitary_mem_nhds_one_of_trivial_at_places
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:01:02.144679+00:00
-- url     : https://prove2.me/theorems/97d1ea1c-a940-5209-815d-7e59d8e63363
-- title:
--   Upper Theory: finite Adelic Unitary mem nhds one of trivial at places
-- statement:
--   The Upper Theory construction uses the finite Adelic Unitary mem nhds one of trivial at places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FiniteAdelicUnitaryMemNhdsOneOfTrivialAtPlaces.lean#L8-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/FiniteAdelicUnitaryMemNhdsOneOfTrivialAtPlaces.lean#L8-L47

import Mathlib
import Definitions.hex_c0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdmissibleLocalComponentDefiniteUnitary
import Definitions.hex_ce.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_GlobFixed
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_6c.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_FiniteAdelicUnitaryMemNhdsOneOfTrivialAtPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.BasicNotions
open scoped TensorProduct

theorem UpperTheory.finiteAdelicUnitary_mem_nhds_one_of_trivial_at_places :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (T : Set (HeightOneSpectrum (𝓞 E))), T.Finite → ∀ U ∈ nhds (1 : finU E n), ∃ S : Finset (HeightOneSpectrum (𝓞 E)), ∀ k : finU E n, (∀ u ∉ T, cLoc u (k : UA E n) ∈ GlobalTheory.LFun.KGL u n) → (∀ u ∈ S, cLoc u (k : UA E n) = 1) → k ∈ U := by sorry
