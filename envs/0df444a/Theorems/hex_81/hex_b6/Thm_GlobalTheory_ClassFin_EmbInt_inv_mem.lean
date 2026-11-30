-- Prove2me | Theorems.hex_81.hex_b6.Thm_GlobalTheory_ClassFin_EmbInt_inv_mem
-- name    : GlobalTheory.ClassFin.EmbInt.inv_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:16:10.878521+00:00
-- url     : https://prove2.me/theorems/81b677f9-ce3f-45e3-80c9-cb6526290bdd
-- title:
--   Emb Int: inv mem
-- statement:
--   The Emb Int construction uses the inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraEmbIntegralAndRational.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/GlFreeAlgebraEmbIntegralAndRational.lean#L42-L57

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

theorem GlobalTheory.ClassFin.EmbInt.inv_mem {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (R₀ : Subring R)
    (M N : Matrix ι ι R) (hNM : N * M = 1) (hM : ∀ p q, M p q ∈ R₀) (hd : N.det ∈ R₀) (p q : ι) :
    N p q ∈ R₀ := by sorry
