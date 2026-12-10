-- Prove2me | Theorems.hex_a1.hex_fe.Thm_GlobalTheory_UnipKill_gl_pow_mulVec
-- name    : GlobalTheory.UnipKill.gl_pow_mulVec
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:37:55.531654+00:00
-- url     : https://prove2.me/theorems/a1feec97-e683-5654-bef4-0ec991d91e01
-- title:
--   Unip Kill: gl pow mul Vec
-- statement:
--   The Unip Kill construction uses the gl pow mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharacterTrivialOnUnitTransvections.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharacterTrivialOnUnitTransvections.lean#L14-L21

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_8c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsometryConjTransvectionScaleStatement
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsotropicDualLatticeVectorStatement
import Definitions.hex_3e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PowMemArithmeticSubgroupOfStabilizerStatement
import Definitions.hex_85.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRealUnitNotRootOfUnityStatement
import Definitions.hex_50.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryStabilizerScalingIsotropicStatement
import Definitions.hex_0e.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdUnitPowSubOneStatement
import Definitions.hex_00.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTrivialOnUnitTransvections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
open GlobalTheory GlobalTheory.UnipKill

theorem GlobalTheory.UnipKill.gl_pow_mulVec {E : Type} [Field E] {N : ℕ} (g : GL (Fin N) E) (ξ : Fin N → E) (ε : E)
    (h : (g : Matrix (Fin N) (Fin N) E).mulVec ξ = ε • ξ) (k : ℕ) :
    ((g ^ k : GL (Fin N) E) : Matrix (Fin N) (Fin N) E).mulVec ξ = ε ^ k • ξ := by sorry
