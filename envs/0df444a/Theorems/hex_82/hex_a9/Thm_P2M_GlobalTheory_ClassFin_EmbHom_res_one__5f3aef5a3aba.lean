-- Prove2me | Theorems.hex_82.hex_a9.Thm_P2M_GlobalTheory_ClassFin_EmbHom_res_one__5f3aef5a3aba
-- name    : P2M_GlobalTheory_ClassFin_EmbHom_res_one__5f3aef5a3aba
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:15:25.880851+00:00
-- url     : https://prove2.me/theorems/82a9221f-6f75-5fe2-a962-26e784784bae
-- title:
--   P2 M Global Theory Class Fin Emb Hom res one  5f3aef5a3aba: P2 M Global Theory Class Fin Emb Hom res one  5f3aef5a3aba
-- statement:
--   The P2 M Global Theory Class Fin Emb Hom res one  5f3aef5a3aba construction uses the P2 M Global Theory Class Fin Emb Hom res one  5f3aef5a3aba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraToSpecialLinearEmbInjectiveHom.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraToSpecialLinearEmbInjectiveHom.lean#L12-L17

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_bf.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_GlFreeAlgebraToSpecialLinearEmbInjectiveHom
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
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.EmbHom
variable {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
  [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A)

theorem P2M_GlobalTheory_ClassFin_EmbHom_res_one__5f3aef5a3aba : res b (1 : Matrix κ κ A) = 1 := by sorry

alias «GlobalTheory».«ClassFin».«EmbHom».«res_one'» := P2M_GlobalTheory_ClassFin_EmbHom_res_one__5f3aef5a3aba
