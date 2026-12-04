-- Prove2me | Theorems.hex_c1.hex_cb.Thm_GlobalTheory_QNormal_inX_of_mem_Ufl
-- name    : GlobalTheory.QNormal.inX_of_mem_Ufl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T11:47:35.623219+00:00
-- url     : https://prove2.me/theorems/c1cb2fcb-fd1f-5d2f-b14e-b791be6f59e2
-- title:
--   QNormal: in X of mem Ufl
-- statement:
--   The QNormal construction uses the in X of mem Ufl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnipotentCharacterArgumentMulStabilizer.lean#L123-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnipotentCharacterArgumentMulStabilizer.lean#L123-L129

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SourceLatticeInvariance
import Definitions.hex_90.hex_5a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LatticeNormalFormUnipotent
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.QNormal
open Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E] {K : Type} [Field K]
variable {F : Type} [Field F] {n c : ℕ}

theorem GlobalTheory.QNormal.inX_of_mem_Ufl {v : Fin (n + c) → F} (hv : v ∈ Loc.Ufl F n c 0) :
    Loc.inX F n c (fun a => v (Fin.castAdd c a)) = v := by sorry
