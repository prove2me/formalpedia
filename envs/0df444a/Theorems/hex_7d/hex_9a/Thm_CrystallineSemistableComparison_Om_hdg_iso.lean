-- Prove2me | Theorems.hex_7d.hex_9a.Thm_CrystallineSemistableComparison_Om_hdg_iso
-- name    : CrystallineSemistableComparison.Om.hdg_iso
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:53:22.739895+00:00
-- url     : https://prove2.me/theorems/7d9a0575-0335-56c2-b635-ca90cbb8b3fb
-- title:
--   Om: hdg iso
-- statement:
--   The Om construction uses the hdg iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/HdgAffIso.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/HdgAffIso.lean#L13-L18

import Mathlib
import Definitions.hex_45.hex_e2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HodgeC
import Definitions.hex_10.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HdgAffIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers GlobalTheory.CechDR GlobalTheory.HodgeCoh
open CrystallineSemistableComparison CrystallineSemistableComparison.Om

theorem CrystallineSemistableComparison.Om.hdg_iso (h : ∀ (K : Type) [Field K] [CharZero K],
    ∃ e : ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [Smooth q] [IsProper q] (a j : ℕ),
      HT.Hdg q a (a + j) ≃ₗ[K] HodgeC q a j,
    ∀ {X Y : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (p : Y ⟶ Spec (CommRingCat.of K)) [Smooth q] [IsProper q]
      [Smooth p] [IsProper p] (u : X ⟶ Y) (hu : u ≫ p = q) (a j : ℕ) (x : HT.Hdg p a (a + j)),
      e q a j (HT.pullH u hu a (a + j) x) = pullC u hu a j (e p a j x)) : type_of% @h := by sorry
