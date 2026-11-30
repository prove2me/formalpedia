-- Prove2me | Theorems.hex_97.hex_7b.Thm_P2M_GlobalTheory_ClassFin_EmbInt_res_mul__ad911a15c615
-- name    : P2M_GlobalTheory_ClassFin_EmbInt_res_mul__ad911a15c615
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:25:23.584038+00:00
-- url     : https://prove2.me/theorems/977b2457-e7a5-4bcd-9cdb-4571e2d2af8c
-- title:
--   P2 M Global Theory Class Fin Emb Int res mul  ad911a15c615: P2 M Global Theory Class Fin Emb Int res mul  ad911a15c615
-- statement:
--   The P2 M Global Theory Class Fin Emb Int res mul  ad911a15c615 construction uses the P2 M Global Theory Class Fin Emb Int res mul  ad911a15c615 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraEmbIntegralAndRational.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraEmbIntegralAndRational.lean#L8-L13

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

theorem P2M_GlobalTheory_ClassFin_EmbInt_res_mul__ad911a15c615 {R A β κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Fintype β] [DecidableEq β]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis β R A) (g h : Matrix κ κ A) :
    res b (g * h) = res b g * res b h := by sorry

alias «GlobalTheory».«ClassFin».«EmbInt».«res_mul'» := P2M_GlobalTheory_ClassFin_EmbInt_res_mul__ad911a15c615
