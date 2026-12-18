-- Prove2me | Theorems.hex_ab.hex_09.Thm_GlobalTheory_T_tame_heckeCharacter_split_place_local_component
-- name    : GlobalTheory.T.tame_heckeCharacter_split_place_local_component
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-17T23:13:17.530383+00:00
-- url     : https://prove2.me/theorems/ab097958-407b-556f-95cf-804bba06dd8e
-- title:
--   T: tame hecke Character split place local component
-- statement:
--   The T construction uses the tame hecke Character split place local component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharacterSplitPlaceLocalComponentStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TameHeckeCharacterSplitPlaceLocalComponentStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterSplitPlaceLocalComponent
import Mathlib
import Definitions.hex_18.hex_a5.Def_Formalism_LocalToGlobal_GaloisLevelStructure_DefsLevel
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_Automorphisms_SplitCoeAlgebraMap
import Definitions.hex_bc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameHeckeCharacterSplitPlaceLocalComponentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tame_heckeCharacter_split_place_local_component : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (s : ReciprocityTheory.Aut.SplitPlace L) (χ : Formalism.L2.Host.HChar L), χ.TameAt s.w → ∃ ξ : (s.v.adicCompletion (maximalRealSubfield L))ˣ →* ℂˣ, NG.IsCompAt χ s ξ ∧ ∀ (u : (s.v.adicCompletion (maximalRealSubfield L))ˣ) (a : 𝓞 L) (k : Lˣ), (k : L) = (a : L) → Valued.v (u : s.v.adicCompletion (maximalRealSubfield L)) = 1 → Valued.v ((u : s.v.adicCompletion (maximalRealSubfield L)) - s.i (a : L)) < 1 → ξ u = χ.locK s.w k := by sorry
