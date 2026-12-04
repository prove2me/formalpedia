-- Prove2me | Theorems.hex_53.hex_69.Thm_GlobalTheory_CompanionTheory_ConeLocal_d_val
-- name    : GlobalTheory.CompanionTheory.ConeLocal.d_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:56:13.607705+00:00
-- url     : https://prove2.me/theorems/5369878c-30b3-58ce-b493-5f7fb98dbf2d
-- title:
--   Cone Local: d val
-- statement:
--   The Cone Local construction uses the d val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepUnique.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RepUnique.lean#L60-L71

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Definitions.hex_d2.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormRespectsFiltration
import Definitions.hex_e2.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameFormCoboundaryRelation
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}

theorem GlobalTheory.CompanionTheory.ConeLocal.d_val {a b : IdF A} {j : ℕ} (f : CH.Cn (sq a b) j) (z : ∀ s : ComposableArrows C j, A.obj (s.obj (Fin.last j)))
    (hv : ∀ s, (show sqM a b _ from f s).1 = Ideal.Quotient.mk _ (z s)) (s : ComposableArrows C (j + 1)) :
    (show sqM a b _ from CH.d _ j f s).1 = Ideal.Quotient.mk _
      (∑ i : Fin (j + 2), (-1 : ℤ) ^ (i : ℕ) • (A.map (toLast i s)).hom (z (face i s))) := by sorry
