-- Prove2me | Theorems.hex_5f.hex_37.Thm_P2M_GlobalTheory_ClassFin_EmbHom_emb_adjugate__360879f993ab
-- name    : P2M_GlobalTheory_ClassFin_EmbHom_emb_adjugate__360879f993ab
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:25:08.216315+00:00
-- url     : https://prove2.me/theorems/5f378b24-ece7-4011-8b71-ff562da41d8c
-- title:
--   P2 M Global Theory Class Fin Emb Hom emb adjugate  360879f993ab: P2 M Global Theory Class Fin Emb Hom emb adjugate  360879f993ab
-- statement:
--   The P2 M Global Theory Class Fin Emb Hom emb adjugate  360879f993ab construction uses the P2 M Global Theory Class Fin Emb Hom emb adjugate  360879f993ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraToSpecialLinearEmbInjectiveHom.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraToSpecialLinearEmbInjectiveHom.lean#L51-L55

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

theorem P2M_GlobalTheory_ClassFin_EmbHom_emb_adjugate__360879f993ab (g : GL κ A) : (emb b g).adjugate = emb b g⁻¹ := by sorry

alias «GlobalTheory».«ClassFin».«EmbHom».«emb_adjugate'» := P2M_GlobalTheory_ClassFin_EmbHom_emb_adjugate__360879f993ab
