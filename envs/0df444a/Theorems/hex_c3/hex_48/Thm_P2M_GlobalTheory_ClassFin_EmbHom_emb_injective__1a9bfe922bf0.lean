-- Prove2me | Theorems.hex_c3.hex_48.Thm_P2M_GlobalTheory_ClassFin_EmbHom_emb_injective__1a9bfe922bf0
-- name    : P2M_GlobalTheory_ClassFin_EmbHom_emb_injective__1a9bfe922bf0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:25:22.275801+00:00
-- url     : https://prove2.me/theorems/c3487acf-e374-494e-be15-66469962cb0e
-- title:
--   P2 M Global Theory Class Fin Emb Hom emb injective  1a9bfe922bf0: P2 M Global Theory Class Fin Emb Hom emb injective  1a9bfe922bf0
-- statement:
--   The P2 M Global Theory Class Fin Emb Hom emb injective  1a9bfe922bf0 construction uses the P2 M Global Theory Class Fin Emb Hom emb injective  1a9bfe922bf0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraToSpecialLinearEmbInjectiveHom.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraToSpecialLinearEmbInjectiveHom.lean#L57-L61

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

theorem P2M_GlobalTheory_ClassFin_EmbHom_emb_injective__1a9bfe922bf0 : Function.Injective (fun g : GL κ A => emb b g) := by sorry

alias «GlobalTheory».«ClassFin».«EmbHom».«emb_injective'» := P2M_GlobalTheory_ClassFin_EmbHom_emb_injective__1a9bfe922bf0
