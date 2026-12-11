-- Prove2me | Theorems.hex_d8.hex_a0.Thm_GlobalTheory_DenseGL_one_add_small
-- name    : GlobalTheory.DenseGL.one_add_small
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T22:24:15.255987+00:00
-- url     : https://prove2.me/theorems/d8a08b52-5ae9-5d4a-8a55-01d11e21fb5c
-- title:
--   Dense GL: one add small
-- statement:
--   The Dense GL construction uses the one add small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NumberFieldGLDenseInCompletionGLTwoSided.lean#L65-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NumberFieldGLDenseInCompletionGLTwoSided.lean#L65-L91

import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_b5.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NumberFieldGLDenseInCompletionGLTwoSided
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DenseGL
variable {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E))

theorem GlobalTheory.DenseGL.one_add_small {n : ℕ} (X : Matrix (Fin n) (Fin n) (P.adicCompletion E))
    (hX : ∀ r s, Valued.v (X r s) < 1) :
    Valued.v (1 + X).det = 1 ∧ ∀ r s, Valued.v ((1 + X)⁻¹ r s) ≤ 1 := by sorry
