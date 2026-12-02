-- Prove2me | Theorems.hex_b0.hex_40.Thm_GlobalTheory_CompanionTheory_FKum_log_of
-- name    : GlobalTheory.CompanionTheory.FKum.log_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:44:42.977151+00:00
-- url     : https://prove2.me/theorems/b0404fbe-4f0f-5ce2-8979-2b44f5bd28a2
-- title:
--   FKum: log of
-- statement:
--   The FKum construction uses the log of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRoot.lean#L168-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRoot.lean#L168-L172

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_01.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRoot
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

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
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FKum
variable {l : ℕ} [Fact l.Prime]
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {M : Model l K} {C : Type 1} [Category.{0} C]
variable {D : LineData M.X} {D' : LineData (gb M)} {π : D'.Y ⟶ D.Y} {G : C ⥤ El M.P}

theorem GlobalTheory.CompanionTheory.FKum.log_of (hN : LcNat) (H : RIn l) (r : Roots l) {D : LineData M.X} (G : C ⥤ El M.P) (n : ℕ) (Λ : Lift G D)
    (z : Cn (probe H r (G ⋙ CategoryOfElements.π _) n).L 2)
    (h : ∀ s : ComposableArrows C 2, IsLog (Ao G (s.obj (Fin.last 2))) n (tei (Ao G (s.obj (Fin.last 2))) (Λ.r s))
      ((ACris.periodT (untilt_epsilon (p := l)) : Acris l) • lcA (Ao G (s.obj (Fin.last 2))) n (z s))) :
    Λ.IsCoc n (tCo G n 2 (lcCo hN H r G n 2 z)) := by sorry
