-- Prove2me | Theorems.hex_72.hex_aa.Thm_GlobalTheory_IwaPlace_BuildQ_mul_tail
-- name    : GlobalTheory.IwaPlace.BuildQ.mul_tail
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:17:13.218197+00:00
-- url     : https://prove2.me/theorems/72aa5538-d4fb-5796-a4c7-a55be28170d7
-- title:
--   Build Q: mul tail
-- statement:
--   The Build Q construction uses the mul tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L20-L22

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

theorem GlobalTheory.IwaPlace.BuildQ.mul_tail {a m n k : ℕ} {A : Mx D a m} {B : Mx D m n} {C : Mx D a n} (h : A ⬝ B = C) (X : Mx D n k) :
    A ⬝ (B ⬝ X) = C ⬝ X := by sorry
