-- Prove2me | Theorems.hex_96.hex_f1.Thm_GlobalTheory_K5_QRoot_phiInv_mk_eq
-- name    : GlobalTheory.K5.QRoot.phiInv_mk_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:45:36.116235+00:00
-- url     : https://prove2.me/theorems/96f1ee95-14fa-4a0b-81b9-9565f75c57f0
-- title:
--   QRoot: phi Inv mk eq
-- statement:
--   The QRoot construction uses the phi Inv mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L232-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsReparametrizationByTowerParameter.lean#L232-L248

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsReparametrizationByTowerParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.QRoot
variable (p : ℕ) [hp : Fact p.Prime] (n : ℕ)

theorem GlobalTheory.K5.QRoot.phiInv_mk_eq (g : Polynomial (O0 p)) :
    phiInv p n (AdjoinRoot.mk (fY p n) g) =
      ∑ j ∈ Finset.range (p ^ n), vO p n ((g %ₘ fY p n).coeff j) * qO p ^ j := by sorry
