-- Prove2me | Theorems.hex_a8.hex_3a.Thm_GlobalTheory_CompanionTheory_GJTwo_WhB_one_le_modulus_of_comb
-- name    : GlobalTheory.CompanionTheory.GJTwo.WhB.one_le_modulus_of_comb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:49:23.850394+00:00
-- url     : https://prove2.me/theorems/a83a9171-9ce4-5738-a6d5-867bd1a89053
-- title:
--   Wh B: one le modulus of comb
-- statement:
--   The Wh B construction uses the one le modulus of comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTemperedBoundDetOne.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerTemperedBoundDetOne.lean#L32-L46

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
import Definitions.hex_1e.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTemperedBoundDetOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.WhB
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJTwo.WhB.one_le_modulus_of_comb {c d e f : F} (hc : c ≠ 0) (he : e ∈ 𝒪[F]) (hf : f ∈ 𝒪[F])
    (hdc : modulus d ≤ modulus c) (h : c * e + d * f = 1) : 1 ≤ modulus c := by sorry
