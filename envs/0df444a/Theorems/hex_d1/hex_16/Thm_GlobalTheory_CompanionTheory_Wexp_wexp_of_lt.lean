-- Prove2me | Theorems.hex_d1.hex_16.Thm_GlobalTheory_CompanionTheory_Wexp_wexp_of_lt
-- name    : GlobalTheory.CompanionTheory.Wexp.wexp_of_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:15:51.341366+00:00
-- url     : https://prove2.me/theorems/d1165d9e-fa67-584f-9b32-392b985554e1
-- title:
--   Wexp: wexp of lt
-- statement:
--   The Wexp construction uses the wexp of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightExponentStrictlyAntitone.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightExponentStrictlyAntitone.lean#L28-L30

import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_37.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightExponentStrictlyAntitone
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Wexp

theorem GlobalTheory.CompanionTheory.Wexp.wexp_of_lt {n : ℕ} (l : Fin (n / 2) → ℤ) (i : Fin n) (h : (i : ℕ) < n / 2) :
    wexp n l i = l ⟨i, h⟩ := by sorry
