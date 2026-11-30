-- Prove2me | Theorems.hex_ae.hex_f2.Thm_MainStatements_WeightKernel_PWeight_conjHom_apply
-- name    : MainStatements.WeightKernel.PWeight.conjHom_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:18:20.361352+00:00
-- url     : https://prove2.me/theorems/aef27eff-f510-5dc9-a412-2f6fe26c1946
-- title:
--   PWeight: conj Hom apply
-- statement:
--   The PWeight construction uses the conj Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeight.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PWeight.lean#L23-L24

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ClosedGraph
import Definitions.hex_12.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOfNearOfCharpolyEq
import Definitions.hex_dd.hex_1c.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PWeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.Orb Matrix
open scoped ContDiff ComplexConjugate
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PWeight
variable {n : ℕ}

theorem MainStatements.WeightKernel.PWeight.conjHom_apply {H : Type} [Group H] (ι : H →* Matrix (Fin n) (Fin n) ℂ) (Q P : Matrix (Fin n) (Fin n) ℂ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (g : H) : conjHom ι Q P hPQ hQP g = Q * ι g * P := by sorry
