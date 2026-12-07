-- Prove2me | Theorems.hex_8f.hex_40.Thm_GlobalTheory_ThK_LemF_StabDec_levi_supp
-- name    : GlobalTheory.ThK.LemF.StabDec.levi_supp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:29.570389+00:00
-- url     : https://prove2.me/theorems/8f4020bc-5013-5588-8919-cc019ea094f2
-- title:
--   Stab Dec: levi supp
-- statement:
--   The Stab Dec construction uses the levi supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerFixesIsotropicVector.lean#L68-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabilizerFixesIsotropicVector.lean#L68-L88

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_1a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFixesIsotropicVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.StabDec
open Matrix GlobalTheory.LeviElem
variable {R : Type} [CommRing R]

theorem GlobalTheory.ThK.LemF.StabDec.levi_supp {b n : ℕ} (ι : Matrix (Fin n) (Fin b) R) (x y : Fin n → R) (Q : Matrix (Fin b ⊕ Fin 2) (Fin n) R)
    (hPQ : fromCols ι (cols2 x y) * Q = 1) (m : Matrix (Fin n) (Fin n) R) (g : Matrix (Fin b) (Fin b) R)
    (hx : m *ᵥ x = x) (hy : m *ᵥ y = y) (hι : m * ι = ι * g) (c : R) (hc : c • (g - 1) = 0) : c • (m - 1) = 0 := by sorry
