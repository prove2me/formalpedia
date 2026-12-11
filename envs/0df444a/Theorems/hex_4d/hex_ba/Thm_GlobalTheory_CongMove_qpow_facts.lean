-- Prove2me | Theorems.hex_4d.hex_ba.Thm_GlobalTheory_CongMove_qpow_facts
-- name    : GlobalTheory.CongMove.qpow_facts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T22:22:51.276681+00:00
-- url     : https://prove2.me/theorems/4dba9eda-0d0c-5c90-b6c6-817d3fe9ac65
-- title:
--   Cong Move: qpow facts
-- statement:
--   The Cong Move construction uses the qpow facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicMatrixCongruenceMoveRationalFrame.lean#L60-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AdelicMatrixCongruenceMoveRationalFrame.lean#L60-L68

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_11.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceMoveRationalFrame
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
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongMove
open GlobalTheory.TwU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ} {P : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.CongMove.qpow_facts (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) :
    iA F E (((qOf P : ℕ) : E) ^ n) * iA F E (((qOf P : ℕ) : E) ^ n)⁻¹ = 1 ∧
      IntAtA (F := F) P (iA F E (((qOf P : ℕ) : E) ^ n)) := by sorry
