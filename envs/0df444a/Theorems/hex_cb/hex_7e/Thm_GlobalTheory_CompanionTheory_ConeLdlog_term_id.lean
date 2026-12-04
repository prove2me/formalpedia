-- Prove2me | Theorems.hex_cb.hex_7e.Thm_GlobalTheory_CompanionTheory_ConeLdlog_term_id
-- name    : GlobalTheory.CompanionTheory.ConeLdlog.term_id
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:48:43.676488+00:00
-- url     : https://prove2.me/theorems/cb7e5517-b230-5b9c-9644-70319ec600ef
-- title:
--   Cone Ldlog: term id
-- statement:
--   The Cone Ldlog construction uses the term id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TopGradedRepRestrict.lean#L115-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TopGradedRepRestrict.lean#L115-L125

import Mathlib
import Definitions.hex_d9.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ZeroC
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_bd.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoords
import Definitions.hex_52.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrame
import Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
import Definitions.hex_3f.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormSumRepresentativeLift
import Definitions.hex_7b.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameTaylorClassEq
import Definitions.hex_96.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedRepRestrict
import Theorems.hex_df.hex_f2.Thm_CrystallineSemistableComparison_Auxff_term_id
import Theorems.hex_af.hex_1d.Thm_GlobalTheory_CompanionTheory_CupAssocC_term_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id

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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLdlog
open GlobalTheory.CompanionTheory.CupRep GlobalTheory.CompanionTheory.ConeLocal.DlogApprox
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}

theorem GlobalTheory.CompanionTheory.ConeLdlog.term_id {n : ℕ} (f : CH.Cn (CH.modF A) n) (s : ComposableArrows C n) (g : Fin (n + 1) → Fin (n + 1))
    (hg : Monotone g) (e : g = id) : CH.term (CH.modF A) s f g hg = f s := by sorry
