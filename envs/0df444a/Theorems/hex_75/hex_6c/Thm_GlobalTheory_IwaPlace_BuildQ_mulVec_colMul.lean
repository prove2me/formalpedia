-- Prove2me | Theorems.hex_75.hex_6c.Thm_GlobalTheory_IwaPlace_BuildQ_mulVec_colMul
-- name    : GlobalTheory.IwaPlace.BuildQ.mulVec_colMul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:15:20.808969+00:00
-- url     : https://prove2.me/theorems/756c2848-a534-5297-b880-622bf900fc0e
-- title:
--   Build Q: mul Vec col Mul
-- statement:
--   The Build Q construction uses the mul Vec col Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L9-L14

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_38.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitarySupportedAtPlaceOfDualIsotropicFram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.BuildQ
variable {D : D7}

theorem GlobalTheory.IwaPlace.BuildQ.mulVec_colMul {m n k : ℕ} (M : Mx D m n) (X : Mx D n k) (i : Fin k) (a : AE D) :
    M *ᵥ colMul X i a = fun r => a * (M ⬝ X) r i := by sorry
