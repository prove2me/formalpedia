-- Prove2me | Theorems.hex_cb.hex_1b.Thm_GlobalTheory_GridPlaces_exists_prime_mem
-- name    : GlobalTheory.GridPlaces.exists_prime_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T12:48:15.258727+00:00
-- url     : https://prove2.me/theorems/cb1b686b-3ba3-5635-9004-1443bc78efc0
-- title:
--   Grid Places: exists prime mem
-- statement:
--   The Grid Places construction uses the exists prime mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOverBoth.lean#L159-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOverBoth.lean#L159-L165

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

theorem GlobalTheory.GridPlaces.exists_prime_mem {Q : Finset (HeightOneSpectrum (𝓞 D.host.E))} (hQ : Formalism.IndefR.Lev.IsTwistPlaces D.host.g Q)
    {P : HeightOneSpectrum (𝓞 D.host.E)} (h : P ∈ Q) :
    ∃ q : ℕ, q.Prime ∧ (q : 𝓞 D.host.E) ∈ P.asIdeal ∧ ∀ i, q ≠ D.host.g i := by sorry
