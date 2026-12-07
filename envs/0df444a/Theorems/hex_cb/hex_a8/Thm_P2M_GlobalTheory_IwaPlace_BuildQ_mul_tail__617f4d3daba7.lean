-- Prove2me | Theorems.hex_cb.hex_a8.Thm_P2M_GlobalTheory_IwaPlace_BuildQ_mul_tail__617f4d3daba7
-- name    : P2M_GlobalTheory_IwaPlace_BuildQ_mul_tail__617f4d3daba7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:16:03.846171+00:00
-- url     : https://prove2.me/theorems/cba8d26c-e077-549e-b48f-cfb81d772d99
-- title:
--   P2 M Global Theory Iwa Place Build Q mul tail  617f4d3daba7: P2 M Global Theory Iwa Place Build Q mul tail  617f4d3daba7
-- statement:
--   The P2 M Global Theory Iwa Place Build Q mul tail  617f4d3daba7 construction uses the P2 M Global Theory Iwa Place Build Q mul tail  617f4d3daba7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L29-L32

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

theorem P2M_GlobalTheory_IwaPlace_BuildQ_mul_tail__617f4d3daba7 {a m n p q k : ℕ} {A : Mx D a m} {B : Mx D m n} {B' : Mx D n p} {B'' : Mx D p q} {C : Mx D a q}
    (h : A ⬝ (B ⬝ (B' ⬝ B'')) = C) (X : Mx D q k) :
    A ⬝ (B ⬝ (B' ⬝ (B'' ⬝ X))) = C ⬝ X := by sorry

alias «GlobalTheory».«IwaPlace».«BuildQ».«mul_tail₄» := P2M_GlobalTheory_IwaPlace_BuildQ_mul_tail__617f4d3daba7
