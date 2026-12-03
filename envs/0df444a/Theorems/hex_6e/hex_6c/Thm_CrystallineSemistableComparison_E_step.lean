-- Prove2me | Theorems.hex_6e.hex_6c.Thm_CrystallineSemistableComparison_E_step
-- name    : CrystallineSemistableComparison.E.step
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T20:38:52.88442+00:00
-- url     : https://prove2.me/theorems/6e6c88e9-c514-5025-b726-c124145a1a8d
-- title:
--   E: step
-- statement:
--   The E construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L70-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L70-L80

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_96.hex_ac.Def_BuildAid_D2
import Definitions.hex_b4.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernClassFamily
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.E
open CH GlobalTheory.EtC
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {C : Type 1} [Category.{0} C]

theorem CrystallineSemistableComparison.E.step (h4 : EtaleFirstChernKummer) (h5 : FKum) (h6 : FRes) (E : EtIn) (hN : LcNat) (H : RIn l) (r : Roots l) (M : Model l K)
    (D : LineData M.X) (D' : LineData (gb M)) (π : D'.Y ⟶ D.Y)
    (hD : D.IsBC (pullback.fst _ _ ≫ pullback.fst _ _ : gb M ⟶ M.X) D' π) (L : cech D'.f ⟶ ofCat (glCat 1)) (hL : D'.IsMap L) (n : ℕ)
    (hI : GlobalTheory.EtC.Inv (l ^ n) (cech D'.f)) (x : Ht (l ^ n) (sch.obj (gb M)) 2 1) (hx : pull _ (cechAug D'.f) _ 2 x = c1 (l ^ n) L)
    (G : C ⥤ El M.P) (Λ : Lift G D) :
    ∃ z : Cn (G ⋙ modF (AcrEl M.P n)) 2, Λ.IsCoc n (tCo G n 2 z) ∧ ∃ hz : d (G ⋙ modF (AcrEl M.P n)) 2 z = 0,
      eG hN H r M G n 1 2 x = (cx (G ⋙ modF (AcrEl M.P n))).cls z hz := by sorry
