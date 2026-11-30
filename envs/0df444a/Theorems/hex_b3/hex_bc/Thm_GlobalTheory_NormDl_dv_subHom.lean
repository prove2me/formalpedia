-- Prove2me | Theorems.hex_b3.hex_bc.Thm_GlobalTheory_NormDl_dv_subHom
-- name    : GlobalTheory.NormDl.dv_subHom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:29:53.44604+00:00
-- url     : https://prove2.me/theorems/b3bce0fe-f7a8-462a-8a9e-e8a24a3919d7
-- title:
--   Norm Dl: dv sub Hom
-- statement:
--   The Norm Dl construction uses the dv sub Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionModPrimePowHeckeNorm.lean#L88-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLogDerivQExpansionModPrimePowHeckeNorm.lean#L88-L91

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
import Definitions.hex_15.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaBasisLinearCombination
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowHeckeNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue GlobalTheory.ThAdd
open scoped MatrixGroups
open GlobalTheory GlobalTheory.NormDl
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)

theorem GlobalTheory.NormDl.dv_subHom {A : ValuationSubring Ω} {l n : ℕ} (j : ℚ) (d : ℕ) [NeZero d] {φ : HahnSeries ℚ Ω} (h : Dv A l n φ) :
    Dv A l n (subHom ε j d φ) := by sorry
