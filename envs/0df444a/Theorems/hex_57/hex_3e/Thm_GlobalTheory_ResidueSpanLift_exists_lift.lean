-- Prove2me | Theorems.hex_57.hex_3e.Thm_GlobalTheory_ResidueSpanLift_exists_lift
-- name    : GlobalTheory.ResidueSpanLift.exists_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:01:56.107508+00:00
-- url     : https://prove2.me/theorems/573e6c27-4125-5d66-b1e1-2592e4d25e3f
-- title:
--   Residue Span Lift: exists lift
-- statement:
--   The Residue Span Lift construction uses the exists lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpanEqTopOfSpanResidueEqTop.lean#L17-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SpanEqTopOfSpanResidueEqTop.lean#L17-L36

import Mathlib
import Definitions.hex_5f.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanEqTopOfSpanResidueEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ResidueSpanLift
open IsLocalRing

theorem GlobalTheory.ResidueSpanLift.exists_lift {O ι : Type} [CommRing O] [IsLocalRing O] {a : ℕ}
    (M : ι → Matrix (Fin a) (Fin a) O) (Y : Matrix (Fin a) (Fin a) (ResidueField O))
    (hY : Y ∈ Submodule.span (ResidueField O)
      (Set.range fun g : ι => (M g).map (residue O))) :
    ∃ Z ∈ Submodule.span O (Set.range M), Z.map (residue O) = Y := by sorry
