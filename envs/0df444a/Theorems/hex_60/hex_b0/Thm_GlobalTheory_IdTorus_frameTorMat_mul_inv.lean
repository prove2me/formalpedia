-- Prove2me | Theorems.hex_60.hex_b0.Thm_GlobalTheory_IdTorus_frameTorMat_mul_inv
-- name    : GlobalTheory.IdTorus.frameTorMat_mul_inv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:21:47.807754+00:00
-- url     : https://prove2.me/theorems/60b0b421-a97d-52ba-bc66-fe4a41760e5f
-- title:
--   Id Torus: frame Tor Mat mul inv
-- statement:
--   The Id Torus construction uses the frame Tor Mat mul inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousSplitTorusSection.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousSplitTorusSection.lean#L43-L53

import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSplitTorusSection
import Theorems.hex_da.hex_15.Thm_GlobalTheory_StdPar_yx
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
open Formalism.UG (cT)
open scoped TensorProduct
open GlobalTheory GlobalTheory.IdTorus
variable {A : Type} [CommRing A] {s : A →+* A} {n r : ℕ} {J : Matrix (Fin n) (Fin n) A}
  {X Y : Matrix (Fin n) (Fin r) A}

theorem GlobalTheory.IdTorus.frameTorMat_mul_inv (xx : cT s X * J * X = 0) (yy : cT s Y * J * Y = 0) (xy : cT s X * J * Y = 1)
    (yx : cT s Y * J * X = 1) (d : Fin r → Aˣ) : frameTorMat s J X Y d * frameTorMat s J X Y d⁻¹ = 1 := by sorry
