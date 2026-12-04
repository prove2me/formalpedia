-- Prove2me | Theorems.hex_53.hex_11.Thm_P2M_GlobalTheory_CompanionTheory_DisoHm_g__mk_dd631292eec3
-- name    : P2M_GlobalTheory_CompanionTheory_DisoHm_g__mk_dd631292eec3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:59:55.68048+00:00
-- url     : https://prove2.me/theorems/5311cc39-5144-534a-bd85-9f5e181e0ef4
-- title:
--   P2 M Global Theory Companion Theory Diso Hm g  mk dd631292eec3: P2 M Global Theory Companion Theory Diso Hm g  mk dd631292eec3
-- statement:
--   The P2 M Global Theory Companion Theory Diso Hm g  mk dd631292eec3 construction uses the P2 M Global Theory Companion Theory Diso Hm g  mk dd631292eec3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmulMPull.lean#L78-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmulMPull.lean#L78-L80

import Mathlib
import Definitions.hex_fe.hex_5b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GradedChartDegrees_LmLeStd
import Definitions.hex_85.hex_cf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GradedChartDegrees_ChartGrConst
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomology
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_c1.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulMPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Diso
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DisoHm
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O)}

theorem P2M_GlobalTheory_CompanionTheory_DisoHm_g__mk_dd631292eec3 (h : OL l O) (Q : ObjectProperty (Thick (smFun X q))) (m : ℕ) (hQ : ∀ T, Q T → Good (l := l) T m)
    (P : ObjectProperty (Thick (Lm h q m))) (hP : ∀ T, P ((GF h Q m hQ).obj T)) (T : Q.FullSubcategory) (a : T.obj.B) :
    gρ h Q m hQ P hP T (Ideal.Quotient.mk (lm (l := l) T.obj m) a) = Ideal.Quotient.mk _ a := by sorry

alias «GlobalTheory».«CompanionTheory».«DisoHm».«gρ_mk» := P2M_GlobalTheory_CompanionTheory_DisoHm_g__mk_dd631292eec3
