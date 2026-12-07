-- Prove2me | Theorems.hex_4a.hex_cd.Thm_GlobalTheory_IwEmb_tau_mul_leviM
-- name    : GlobalTheory.IwEmb.tau_mul_leviM
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:02.768054+00:00
-- url     : https://prove2.me/theorems/4acdfd1c-7313-50d5-b6ba-ce80e456e8cb
-- title:
--   Iw Emb: tau mul levi M
-- statement:
--   The Iw Emb construction uses the tau mul levi M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalClosedBis.lean#L119-L121

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwEmb
open Matrix GlobalTheory.LeviElem
variable {A : Type} [CommRing A] {b : ℕ} {x y : Fin (b + 2) → A} {ι : Matrix (Fin (b + 2)) (Fin b) A}
  {Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) A}

theorem GlobalTheory.IwEmb.tau_mul_leviM (hQP : Q * frame x y ι = 1) {N : Matrix (Fin (b + 2)) (Fin (b + 2)) A} (hN : IsUnipMat x ι N)
    (G : Matrix (Fin b) (Fin b) A) (t s : A) : tau Q x (N * leviM x y ι Q G t s) = t := by sorry
