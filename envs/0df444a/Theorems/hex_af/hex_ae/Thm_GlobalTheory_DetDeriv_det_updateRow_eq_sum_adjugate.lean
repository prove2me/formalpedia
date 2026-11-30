-- Prove2me | Theorems.hex_af.hex_ae.Thm_GlobalTheory_DetDeriv_det_updateRow_eq_sum_adjugate
-- name    : GlobalTheory.DetDeriv.det_updateRow_eq_sum_adjugate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:53:00.549626+00:00
-- url     : https://prove2.me/theorems/afaeee8c-39bd-4af9-83c7-e99ede362eaa
-- title:
--   Det Deriv: det update Row eq sum adjugate
-- statement:
--   The Det Deriv construction uses the det update Row eq sum adjugate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationDetEqDoubleSumAdjugateEntry.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationDetEqDoubleSumAdjugateEntry.lean#L42-L46

import Mathlib
import Definitions.hex_f7.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationDetEqDoubleSumAdjugateEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open GlobalTheory GlobalTheory.DetDeriv

theorem GlobalTheory.DetDeriv.det_updateRow_eq_sum_adjugate {R : Type} [CommRing R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (M : Matrix ι ι R) (t : ι) (v : ι → R) :
    (M.updateRow t v).det = ∑ j, M.adjugate j t * v j := by sorry
