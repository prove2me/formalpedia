-- Prove2me | Theorems.hex_8b.hex_f6.Thm_LateralTheory_E_IntHensPf_jac
-- name    : LateralTheory.E.IntHensPf.jac
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:55:46.803943+00:00
-- url     : https://prove2.me/theorems/8bf6c47c-6079-5762-9e6b-d8e106382f01
-- title:
--   Int Hens Pf: jac
-- statement:
--   The Int Hens Pf construction uses the jac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntHensPf.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntHensPf.lean#L20-L26

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntPBPf
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_08.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_IntHensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.IntHensPf

theorem LateralTheory.E.IntHensPf.jac (A B : Type) [CommRing A] [CommRing B] [IsLocalRing A] [Algebra A B] [Algebra.IsIntegral A B] :
    (maximalIdeal A).map (algebraMap A B) ≤ (⊥ : Ideal B).jacobson := by sorry
