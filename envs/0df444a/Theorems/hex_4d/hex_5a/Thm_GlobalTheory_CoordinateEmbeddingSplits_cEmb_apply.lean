-- Prove2me | Theorems.hex_4d.hex_5a.Thm_GlobalTheory_CoordinateEmbeddingSplits_cEmb_apply
-- name    : GlobalTheory.CoordinateEmbeddingSplits.cEmb_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:03:23.099666+00:00
-- url     : https://prove2.me/theorems/4d5ac6b5-b22e-5fd3-8b1a-527d4d656609
-- title:
--   Coordinate Embedding Splits: c Emb apply
-- statement:
--   The Coordinate Embedding Splits construction uses the c Emb apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ContinuousOfMem.lean#L99-L100

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_10.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.CoordinateEmbeddingSplits
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CoordinateEmbeddingSplits.cEmb_apply (τ : E →+* ℂ) (x : UA E n) (i j : Fin n) :
    (cEmb τ x).val i j = coord τ (pInf E (x.1.val i j)) := by sorry
