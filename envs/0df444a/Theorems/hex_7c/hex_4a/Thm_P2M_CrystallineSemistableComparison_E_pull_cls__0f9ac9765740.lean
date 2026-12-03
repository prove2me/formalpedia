-- Prove2me | Theorems.hex_7c.hex_4a.Thm_P2M_CrystallineSemistableComparison_E_pull_cls__0f9ac9765740
-- name    : P2M_CrystallineSemistableComparison_E_pull_cls__0f9ac9765740
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T20:38:52.844418+00:00
-- url     : https://prove2.me/theorems/7c4aec2e-2e37-54d3-83d1-e75c95783a70
-- title:
--   P2 M Crystalline Semistable Comparison E pull cls  0f9ac9765740: P2 M Crystalline Semistable Comparison E pull cls  0f9ac9765740
-- statement:
--   The P2 M Crystalline Semistable Comparison E pull cls  0f9ac9765740 construction uses the P2 M Crystalline Semistable Comparison E pull cls  0f9ac9765740 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L25-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/KummerCupProducts/FirstChernClassFamily.lean#L25-L32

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

theorem P2M_CrystallineSemistableComparison_E_pull_cls__0f9ac9765740 {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C D T P : Type 1} [Category.{0} C] [Category.{0} D]
    [Category.{0} T] [Category.{0} P] (G : C ⥤ D) (π : D ⥤ T) (ι : T ⥤ P) (A : P ⥤ CommAlgCat.{0} R')
    {L : C ⥤ ModuleCat.{0} R} (m : Mor L (modF (((G ⋙ π) ⋙ ι) ⋙ A)) σ) (z : Cn L 2) (hz : d L 2 z = 0) (a : CH.H L 2)
    (ha : a = (cx L).cls z hz) :
    ∃ hz' : d (G ⋙ modF ((π ⋙ ι) ⋙ A)) 2 (m.pullC 2 z) = 0,
      @Eq (CH.H (G ⋙ modF ((π ⋙ ι) ⋙ A)) 2) (m.pull 2 a) ((cx (G ⋙ modF ((π ⋙ ι) ⋙ A))).cls (m.pullC 2 z) hz') := by sorry

alias «CrystallineSemistableComparison».«E».«pull_cls'» := P2M_CrystallineSemistableComparison_E_pull_cls__0f9ac9765740
