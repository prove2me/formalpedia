-- Prove2me | Theorems.hex_4f.hex_87.Thm_P2M_GlobalTheory_CompanionTheory_Staircase_term__C_c83f53fcf22f
-- name    : P2M_GlobalTheory_CompanionTheory_Staircase_term__C_c83f53fcf22f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:20.453178+00:00
-- url     : https://prove2.me/theorems/4f876e24-4cd5-599c-8608-d7f3ab8e43aa
-- title:
--   P2 M Global Theory Companion Theory Staircase term  C c83f53fcf22f: P2 M Global Theory Companion Theory Staircase term  C c83f53fcf22f
-- statement:
--   The P2 M Global Theory Companion Theory Staircase term  C c83f53fcf22f construction uses the P2 M Global Theory Companion Theory Staircase term  C c83f53fcf22f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignCancel.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignCancel.lean#L15-L18

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_0b.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignCancel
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
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Staircase
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]

theorem P2M_GlobalTheory_CompanionTheory_Staircase_term__C_c83f53fcf22f {F : C ⥤ ModuleCat.{0} R} (T : Res.{1} F) (hT : T.Good) {p n : ℕ}
    (s : ComposableArrows C n) (z : Cn F p) (g : Fin (p + 1) → Fin (n + 1)) (hg : Monotone g) :
    term (T.K 0) s (T.ιC p z) g hg = T.ι _ (term F s z g hg) := by sorry

alias «GlobalTheory».«CompanionTheory».«Staircase».«term_ιC» := P2M_GlobalTheory_CompanionTheory_Staircase_term__C_c83f53fcf22f
