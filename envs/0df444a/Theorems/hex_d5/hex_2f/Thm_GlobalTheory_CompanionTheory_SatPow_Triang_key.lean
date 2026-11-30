-- Prove2me | Theorems.hex_d5.hex_2f.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_key
-- name    : GlobalTheory.CompanionTheory.SatPow.Triang.key
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:35:55.760347+00:00
-- url     : https://prove2.me/theorems/d52f2a9b-7136-5644-9f51-d5dff6d7e819
-- title:
--   Triang: key
-- statement:
--   The Triang construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatWeightDecreases.lean#L197-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatWeightDecreases.lean#L197-L256

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_9a.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IwahoriEntryBound
import Definitions.hex_3c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.Triang
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SatPow.Triang.key {R I B T : Matrix (Fin n) (Fin n) L} {π π' : Equiv.Perm (Fin n)}
    (hR : IwEnt R) (hRd : ∀ i, Valued.v (R i i) = 1) (hI : IwEnt I) (hId : ∀ i, Valued.v (I i i) = 1)
    (hBz : ∀ a, B a a ≠ 0) (hTz : ∀ a, T a a ≠ 0)
    (hdom : ∀ i j, i < j → ordL (T j j) < ordL (T i i))
    (hB : ∀ i j, j < i → B i j = 0)
    (hg : ∀ a c, R (π a) c * T c c = ∑ x, B a x * I (π' x) c) (m : ℕ) :
    ∑ a : Up n m, ordL (T (π' a.1) (π' a.1)) ≤ ∑ a : Up n m, ordL (T (π a.1) (π a.1)) ∧
    (∑ a : Up n m, ordL (T (π' a.1) (π' a.1)) = ∑ a : Up n m, ordL (T (π a.1) (π a.1)) →
      (∀ x : Up n m, ∃ y : Up n m, π y.1 = π' x.1) ∧
        ∑ a : Up n m, ordL (B a.1 a.1) = ∑ a : Up n m, ordL (T (π a.1) (π a.1))) := by sorry
