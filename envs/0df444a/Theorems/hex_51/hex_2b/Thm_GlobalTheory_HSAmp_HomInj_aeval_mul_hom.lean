-- Prove2me | Theorems.hex_51.hex_2b.Thm_GlobalTheory_HSAmp_HomInj_aeval_mul_hom
-- name    : GlobalTheory.HSAmp.HomInj.aeval_mul_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:59:39.871629+00:00
-- url     : https://prove2.me/theorems/512b3c34-c929-5e0e-9669-a543fb3d7e8a
-- title:
--   Hom Inj: aeval mul hom
-- statement:
--   The Hom Inj construction uses the aeval mul hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousFormCombinationEqZeroIndependent.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousFormCombinationEqZeroIndependent.lean#L11-L22

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_04.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousFormCombinationEqZeroIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSAmp GlobalTheory.HSAmp.HomInj

theorem GlobalTheory.HSAmp.HomInj.aeval_mul_hom {σ R A : Type} [CommRing R] [CommRing A] [Algebra R A] {P : MvPolynomial σ R} {q : ℕ} (hP : P.IsHomogeneous q)
    (c : A) (z : σ → A) : aeval (fun i => c * z i) P = c ^ q * aeval z P := by sorry
