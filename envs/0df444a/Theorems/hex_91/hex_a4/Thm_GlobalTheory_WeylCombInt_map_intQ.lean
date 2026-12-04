-- Prove2me | Theorems.hex_91.hex_a4.Thm_GlobalTheory_WeylCombInt_map_intQ
-- name    : GlobalTheory.WeylCombInt.map_intQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:57:24.369877+00:00
-- url     : https://prove2.me/theorems/91a4c833-efc6-50f1-9c83-4351a4eb1a98
-- title:
--   Weyl Comb Int: map int Q
-- statement:
--   The Weyl Comb Int construction uses the map int Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CombMemIff.lean#L70-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CombMemIff.lean#L70-L74

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
import Definitions.hex_59.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombMemIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylCombInt
open Formalism.L2.DIV

theorem GlobalTheory.WeylCombInt.map_intQ (p : ℕ) [Fact p.Prime] (N : ℕ) (w : MvPolynomial (Fin N × Fin N) ℤ) :
    map (algebraMap ℚ ℂ_[p]) (Formalism.GradedWeylDivisibility.intQ N N w) = map (Int.castRingHom ℂ_[p]) w := by sorry
