-- Prove2me | Theorems.hex_db.hex_21.Thm_P2M_GlobalTheory_IwaPlace_BuildQ_mul_tail__777dd7084ffb
-- name    : P2M_GlobalTheory_IwaPlace_BuildQ_mul_tail__777dd7084ffb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:14:18.640678+00:00
-- url     : https://prove2.me/theorems/db21b7b4-5c79-58ed-ab8b-f3daf4b11dfb
-- title:
--   P2 M Global Theory Iwa Place Build Q mul tail  777dd7084ffb: P2 M Global Theory Iwa Place Build Q mul tail  777dd7084ffb
-- statement:
--   The P2 M Global Theory Iwa Place Build Q mul tail  777dd7084ffb construction uses the P2 M Global Theory Iwa Place Build Q mul tail  777dd7084ffb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L24-L27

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

theorem P2M_GlobalTheory_IwaPlace_BuildQ_mul_tail__777dd7084ffb {a m n p k : ℕ} {A : Mx D a m} {B : Mx D m n} {B' : Mx D n p} {C : Mx D a p}
    (h : A ⬝ (B ⬝ B') = C) (X : Mx D p k) :
    A ⬝ (B ⬝ (B' ⬝ X)) = C ⬝ X := by sorry

alias «GlobalTheory».«IwaPlace».«BuildQ».«mul_tail₃» := P2M_GlobalTheory_IwaPlace_BuildQ_mul_tail__777dd7084ffb
