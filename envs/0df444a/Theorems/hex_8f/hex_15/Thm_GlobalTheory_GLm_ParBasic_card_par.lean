-- Prove2me | Theorems.hex_8f.hex_15.Thm_GlobalTheory_GLm_ParBasic_card_par
-- name    : GlobalTheory.GLm.ParBasic.card_par
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:02:27.088127+00:00
-- url     : https://prove2.me/theorems/8f15675f-bbbc-4233-9cba-0645763325f8
-- title:
--   Par Basic: card par
-- statement:
--   The Par Basic construction uses the card par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicUnitriangularSubgroupsGLnPrimeFiel.lean#L124-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BlockParabolicUnitriangularSubgroupsGLnPrimeFiel.lean#L124-L136

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.ParBasic
variable {g : ℕ} [Fact g.Prime] {a b : ℕ}

theorem GlobalTheory.GLm.ParBasic.card_par :
    (Finset.univ.filter fun x : Gn g (a + b) => InPar a (x : Mt g (a + b))).card =
      Fintype.card (Gn g a) * Fintype.card (Gn g b) * g ^ (a * b) := by sorry
