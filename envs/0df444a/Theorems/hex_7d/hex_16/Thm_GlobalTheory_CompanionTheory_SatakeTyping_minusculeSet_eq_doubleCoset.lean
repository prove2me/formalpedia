-- Prove2me | Theorems.hex_7d.hex_16.Thm_GlobalTheory_CompanionTheory_SatakeTyping_minusculeSet_eq_doubleCoset
-- name    : GlobalTheory.CompanionTheory.SatakeTyping.minusculeSet_eq_doubleCoset
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:06:38.519222+00:00
-- url     : https://prove2.me/theorems/7d164ddb-181c-5913-a7e2-9c447f7f6197
-- title:
--   Satake Typing: minuscule Set eq double Coset
-- statement:
--   The Satake Typing construction uses the minuscule Set eq double Coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinusculeSetEqDoubleCoset.lean#L88-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinusculeSetEqDoubleCoset.lean#L88-L136

import Mathlib
import Definitions.hex_32.hex_4d.Def_P2M_Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_lift_levelP_alt__5bbeee27cb21a42c
import Definitions.hex_5c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormSatakeLeOfUnitarySphericalGL
import Definitions.hex_2c.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinusculeSetEqDoubleCoset
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.LFun GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
  GroundTheory.Automorphic.GLnLocal PositivityTheory.JacquetShalikaLocal Matrix
open ValuativeRel (valuation)
open scoped ValuativeRel
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeTyping
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatakeTyping.minusculeSet_eq_doubleCoset {j : ℕ} (hj : j ≤ n) :
    {g : GL (Fin n) F | ∃ a ∈ Formalism.UG.GLint (Fin n) 𝒪[F], ∃ b ∈ Formalism.UG.GLint (Fin n) 𝒪[F],
      (g : Matrix (Fin n) (Fin n) F) = (a : Matrix (Fin n) (Fin n) F) *
        Formalism.UG.diagJ n (uniformizer F : F) j * (b : Matrix (Fin n) (Fin n) F)} = minusculeSet F n j := by sorry
