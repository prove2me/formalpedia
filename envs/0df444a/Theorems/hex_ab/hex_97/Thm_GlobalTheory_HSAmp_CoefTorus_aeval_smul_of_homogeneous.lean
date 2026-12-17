-- Prove2me | Theorems.hex_ab.hex_97.Thm_GlobalTheory_HSAmp_CoefTorus_aeval_smul_of_homogeneous
-- name    : GlobalTheory.HSAmp.CoefTorus.aeval_smul_of_homogeneous
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:52:30.659617+00:00
-- url     : https://prove2.me/theorems/ab977c4c-42c4-5dec-bdef-86ea7b5ad5d5
-- title:
--   Coef Torus: aeval smul of homogeneous
-- statement:
--   The Coef Torus construction uses the aeval smul of homogeneous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsCoeffLeOfHomogeneousTorusBound.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsCoeffLeOfHomogeneousTorusBound.lean#L11-L17

import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_b6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsCoeffLeOfHomogeneousTorusBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.CoefTorus

theorem GlobalTheory.HSAmp.CoefTorus.aeval_smul_of_homogeneous {n q : ℕ} {T : MvPolynomial (Fin n) ℤ} (hT : T.IsHomogeneous q)
    (c : ℂ) (z : Fin n → ℂ) : aeval (c • z) T = c ^ q * aeval z T := by sorry
