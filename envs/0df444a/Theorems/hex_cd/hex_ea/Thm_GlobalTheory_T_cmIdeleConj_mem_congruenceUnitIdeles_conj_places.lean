-- Prove2me | Theorems.hex_cd.hex_ea.Thm_GlobalTheory_T_cmIdeleConj_mem_congruenceUnitIdeles_conj_places
-- name    : GlobalTheory.T.cmIdeleConj_mem_congruenceUnitIdeles_conj_places
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:04:54.752337+00:00
-- url     : https://prove2.me/theorems/cdeae9a8-647e-5b44-8773-d756a63f333a
-- title:
--   T: cm Idele Conj mem congruence Unit Ideles conj places
-- statement:
--   The T construction uses the cm Idele Conj mem congruence Unit Ideles conj places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmIdeleConjMemCongruenceUnitIdelesConjPlacesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CmIdeleConjMemCongruenceUnitIdelesConjPlacesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_70.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmIdeleConjMemCongruenceUnitIdelesConjPlaces
import Definitions.hex_42.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EqOneOfMemLev
import Definitions.hex_c6.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmIdeleConjMemCongruenceUnitIdelesConjPlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host
open GlobalTheory.HeckeUnrExt
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele (ideleMap ideleConj)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cmIdeleConj_mem_congruenceUnitIdeles_conj_places : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (T : Set (HeightOneSpectrum (𝓞 E))) (N : ℕ) (u : Ideles E), u ∈ levT E T N → ideleConj (maximalRealSubfield E) E u ∈ levT E {w | ∀ w' : HeightOneSpectrum (𝓞 E), w'.under (𝓞 (maximalRealSubfield E)) = w.under (𝓞 (maximalRealSubfield E)) → w' ∈ T} N := by sorry
