-- Prove2me | Theorems.hex_d4.hex_a1.Thm_GlobalTheory_IdTorus_torusFrame_mul_diag
-- name    : GlobalTheory.IdTorus.torusFrame_mul_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:47:31.952926+00:00
-- url     : https://prove2.me/theorems/d4a1be71-25a6-5153-8f09-53b6ce3706e6
-- title:
--   Id Torus: torus Frame mul diag
-- statement:
--   The Id Torus construction uses the torus Frame mul diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSplitTorusRationalPoints.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RationalSplitTorusRationalPoints.lean#L45-L51

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_a3.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsTerLast
import Definitions.hex_ba.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPoints
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
open Formalism.UG (cT)
open GlobalTheory GlobalTheory.IdTorus
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.IdTorus.torusFrame_mul_diag {R : Type} [CommRing R] {n r : ℕ} {X Y : Matrix (Fin n) (Fin r) R}
    {Xs Ys : Matrix (Fin r) (Fin n) R} (hxx : Xs * X = 0) (hyy : Ys * Y = 0) (hxy : Xs * Y = 1) (hyx : Ys * X = 1)
    (d d' c c' : Fin r → R) :
    (1 + X * diagonal (fun k => d k - 1) * Ys + Y * diagonal (fun k => d' k - 1) * Xs) *
      (1 + X * diagonal (fun k => c k - 1) * Ys + Y * diagonal (fun k => c' k - 1) * Xs) =
      1 + X * diagonal (fun k => d k * c k - 1) * Ys + Y * diagonal (fun k => d' k * c' k - 1) * Xs := by sorry
