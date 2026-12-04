-- Prove2me | Theorems.hex_ab.hex_a2.Thm_GlobalTheory_GridPlaces_exists_primes
-- name    : GlobalTheory.GridPlaces.exists_primes
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:05:26.915009+00:00
-- url     : https://prove2.me/theorems/aba29f5f-0c26-5194-ae80-f040df5b69fa
-- title:
--   Grid Places: exists primes
-- statement:
--   The Grid Places construction uses the exists primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOverBoth.lean#L167-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOverBoth.lean#L167-L190

import Mathlib
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BasePlaceNotMemChiGridBadPlaces
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_4d.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnderEqOrSmulUnderEq
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_b8.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOverBoth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GridPlaces
open Formalism.L2.Col
variable {D : D7}

theorem GlobalTheory.GridPlaces.exists_primes {T : Type} (L : LevCh D T) {μ0 : T} (hL : L.Is μ0) (p : ℕ) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 D.host.K), p.Prime → (p : 𝓞 D.host.K) ∈ 𝔭.asIdeal ∧
      (∀ k, p = D.host.g k → 𝔭 = L.C.P.pb k) ∧
      (p = D.host.pde ∨ p = D.host.pde' →
        ∀ t, ∀ P ∈ L.Q t, (p : 𝓞 D.host.E) ∈ P.asIdeal → P.under (𝓞 D.host.K) = 𝔭) := by sorry
