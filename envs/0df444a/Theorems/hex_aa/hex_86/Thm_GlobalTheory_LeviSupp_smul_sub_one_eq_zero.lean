-- Prove2me | Theorems.hex_aa.hex_86.Thm_GlobalTheory_LeviSupp_smul_sub_one_eq_zero
-- name    : GlobalTheory.LeviSupp.smul_sub_one_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:53.802167+00:00
-- url     : https://prove2.me/theorems/aa86e1c7-0e4b-57de-b51f-535bbb763b76
-- title:
--   Levi Supp: smul sub one eq zero
-- statement:
--   The Levi Supp construction uses the smul sub one eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSectionArchimedean.lean#L17-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviSectionArchimedean.lean#L17-L41

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_bb.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviSectionArchimedean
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
open GlobalTheory GlobalTheory.LeviSupp
open Matrix GlobalTheory.LeviElem
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.LeviSupp.smul_sub_one_eq_zero {n b : ℕ} {R : Type} [CommRing R] [Algebra (AF F) R] (M : Matrix (Fin n) (Fin n) R)
    (ι : Matrix (Fin n) (Fin b) R) (x y : Fin n → R) (Q : Matrix (Fin b ⊕ Fin 2) (Fin n) R)
    (hPQ : fromCols ι (cols2 x y) * Q = 1) (t s : R) (hx : M *ᵥ x = t • x) (hy : M *ᵥ y = s • y) (hι : M * ι = ι)
    (u : AF F) (ht : u • (t - 1) = 0) (hs : u • (s - 1) = 0) : u • (M - 1) = 0 := by sorry
