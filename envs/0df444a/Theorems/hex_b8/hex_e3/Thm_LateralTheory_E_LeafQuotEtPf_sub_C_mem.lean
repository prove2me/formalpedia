-- Prove2me | Theorems.hex_b8.hex_e3.Thm_LateralTheory_E_LeafQuotEtPf_sub_C_mem
-- name    : LateralTheory.E.LeafQuotEtPf.sub_C_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:50:39.309899+00:00
-- url     : https://prove2.me/theorems/b8e370f0-0cda-57d5-a58e-39cb3289fb27
-- title:
--   Leaf Quot Et Pf: sub C mem
-- statement:
--   The Leaf Quot Et Pf construction uses the sub C mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQuotEtPf.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafQuotEtPf.lean#L11-L22

import Definitions.hex_ca.hex_f2.Def_Development_EtaleCohomology_EtaleSheaves_LeafRoofEtPPf
import Definitions.hex_87.hex_0f.Def_Development_EtaleCohomology_EtaleSheaves_LeafQuotEtPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.LeafQuotEtPf

theorem LateralTheory.E.LeafQuotEtPf.sub_C_mem {d : ℕ} {C : Type} [CommRing C] (p : MvPolynomial (Fin d) C) :
    p - MvPolynomial.C (MvPolynomial.constantCoeff p) ∈ J0 d C := by sorry
