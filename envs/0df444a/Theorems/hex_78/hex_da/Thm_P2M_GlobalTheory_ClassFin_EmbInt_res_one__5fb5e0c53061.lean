-- Prove2me | Theorems.hex_78.hex_da.Thm_P2M_GlobalTheory_ClassFin_EmbInt_res_one__5fb5e0c53061
-- name    : P2M_GlobalTheory_ClassFin_EmbInt_res_one__5fb5e0c53061
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:25:05.257386+00:00
-- url     : https://prove2.me/theorems/78da5920-fb90-5b82-8a06-f7ad8566f1ef
-- title:
--   P2 M Global Theory Class Fin Emb Int res one  5fb5e0c53061: P2 M Global Theory Class Fin Emb Int res one  5fb5e0c53061
-- statement:
--   The P2 M Global Theory Class Fin Emb Int res one  5fb5e0c53061 construction uses the P2 M Global Theory Class Fin Emb Int res one  5fb5e0c53061 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraEmbIntegralAndRational.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraEmbIntegralAndRational.lean#L15-L25

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_b7.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraEmbIntegralAndRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.EmbInt

theorem P2M_GlobalTheory_ClassFin_EmbInt_res_one__5fb5e0c53061 {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A) :
    res b (1 : Matrix κ κ A) = 1 := by sorry

alias «GlobalTheory».«ClassFin».«EmbInt».«res_one'» := P2M_GlobalTheory_ClassFin_EmbInt_res_one__5fb5e0c53061
