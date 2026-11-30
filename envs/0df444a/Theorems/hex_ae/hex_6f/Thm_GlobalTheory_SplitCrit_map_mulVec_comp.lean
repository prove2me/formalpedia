-- Prove2me | Theorems.hex_ae.hex_6f.Thm_GlobalTheory_SplitCrit_map_mulVec_comp
-- name    : GlobalTheory.SplitCrit.map_mulVec_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:23:40.056073+00:00
-- url     : https://prove2.me/theorems/ae6fb763-16ae-5387-a501-56e9df769f26
-- title:
--   Split Crit: map mul Vec comp
-- statement:
--   The Split Crit construction uses the map mul Vec comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAbsolutelyIrreducibleSplitRepOfConstituentMode.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAbsolutelyIrreducibleSplitRepOfConstituentMode.lean#L15-L17

import Mathlib
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SplitRep
import Definitions.hex_ba.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SemisimpleMatrixRepIsInternalIrreducible
import Definitions.hex_f9.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrSubOfIsIrrSubMapStatement
import Definitions.hex_bd.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MatrixSystemNonzeroSolutionDescendsStatement
import Definitions.hex_73.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAbsolutelyIrreducibleSplitRepOfConstituentMode
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial
open GlobalTheory GlobalTheory.SplitCrit
variable {k L : Type} [Field k] [Field L]

theorem GlobalTheory.SplitCrit.map_mulVec_comp (f : k →+* L) {m n : ℕ} (M : Matrix (Fin m) (Fin n) k) (v : Fin n → k) :
    (M.map f).mulVec (f ∘ v) = f ∘ M.mulVec v := by sorry
