-- Prove2me | Theorems.hex_7a.hex_52.Thm_GlobalTheory_SplitCrit_ext_le_comap
-- name    : GlobalTheory.SplitCrit.ext_le_comap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:07:36.561368+00:00
-- url     : https://prove2.me/theorems/7a520563-fba5-5366-afb3-e6fa46b27b6b
-- title:
--   Split Crit: ext le comap
-- statement:
--   The Split Crit construction uses the ext le comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAbsolutelyIrreducibleSplitRepOfConstituentMode.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAbsolutelyIrreducibleSplitRepOfConstituentMode.lean#L19-L26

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

theorem GlobalTheory.SplitCrit.ext_le_comap (f : k →+* L) {m n : ℕ} (M : Matrix (Fin m) (Fin n) k)
    (U : Submodule k (Fin n → k)) (U' : Submodule k (Fin m → k)) (h : ∀ v ∈ U, M.mulVec v ∈ U') :
    ext f U ≤ (ext f U').comap (M.map f).mulVecLin := by sorry
