-- Prove2me | Theorems.hex_cc.hex_9e.Thm_GlobalTheory_LeviGramDual_gamInv_mul
-- name    : GlobalTheory.LeviGramDual.gamInv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:12.06846+00:00
-- url     : https://prove2.me/theorems/cc9e0625-7471-55cd-8858-1a445fafaf00
-- title:
--   Levi Gram Dual: gam Inv mul
-- statement:
--   The Levi Gram Dual construction uses the gam Inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L131-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L131-L152

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique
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
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open GlobalTheory GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]

theorem GlobalTheory.LeviGramDual.gamInv_mul {m : ℕ} (K : GL (Fin m) R) :
    gamInv ((K⁻¹ : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) * gamS (K : Matrix (Fin m) (Fin m) R) = 1 := by sorry
