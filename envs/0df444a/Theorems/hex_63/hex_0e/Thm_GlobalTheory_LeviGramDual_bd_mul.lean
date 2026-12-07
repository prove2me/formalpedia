-- Prove2me | Theorems.hex_63.hex_0e.Thm_GlobalTheory_LeviGramDual_bd_mul
-- name    : GlobalTheory.LeviGramDual.bd_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:32:10.205148+00:00
-- url     : https://prove2.me/theorems/630e9a85-6dc5-5c27-ae98-efb27a27c9f2
-- title:
--   Levi Gram Dual: bd mul
-- statement:
--   The Levi Gram Dual construction uses the bd mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L14-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L14-L22

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open GlobalTheory GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]

theorem GlobalTheory.LeviGramDual.bd_mul {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → Type} [∀ a, Fintype (d a)]
    [∀ a, DecidableEq (d a)] {p : Type} (g : ∀ a, Matrix (d a) (d a) R) (X : Matrix (Σ a, d a) p R)
    (a : ι) (i : d a) (q : p) :
    (blockDiagonal' g * X) ⟨a, i⟩ q = ∑ k, g a i k * X ⟨a, k⟩ q := by sorry
