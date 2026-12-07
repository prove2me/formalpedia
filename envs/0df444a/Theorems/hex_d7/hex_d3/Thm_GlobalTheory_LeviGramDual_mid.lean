-- Prove2me | Theorems.hex_d7.hex_d3.Thm_GlobalTheory_LeviGramDual_mid
-- name    : GlobalTheory.LeviGramDual.mid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:30.50675+00:00
-- url     : https://prove2.me/theorems/d7d3dfa6-eb2d-5b4b-a5ca-e7c13cf67233
-- title:
--   Levi Gram Dual: mid
-- statement:
--   The Levi Gram Dual construction uses the mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L104-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviEmbeddingGammaStabilizerUnique.lean#L104-L117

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

theorem GlobalTheory.LeviGramDual.mid {m : ℕ} (A K : GL (Fin m) R) (i j : Fin m) :
    ∑ x, (∑ k, (A : Matrix (Fin m) (Fin m) R)ᵀ i k * (K : Matrix (Fin m) (Fin m) R) k x) *
      ((K⁻¹ * gT A⁻¹ * K : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) x j = (K : Matrix (Fin m) (Fin m) R) i j := by sorry
