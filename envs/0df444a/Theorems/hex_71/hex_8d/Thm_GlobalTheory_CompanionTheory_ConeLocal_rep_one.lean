-- Prove2me | Theorems.hex_71.hex_8d.Thm_GlobalTheory_CompanionTheory_ConeLocal_rep_one
-- name    : GlobalTheory.CompanionTheory.ConeLocal.rep_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T07:35:57.742591+00:00
-- url     : https://prove2.me/theorems/718d5348-736b-53a5-9c9f-ce8bb5617fb1
-- title:
--   Cone Local: rep one
-- statement:
--   The Cone Local construction uses the rep one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvProd.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InvProd.lean#L69-L77

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_ff.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLocalFrameOfCoordsStatement
import Definitions.hex_ac.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorOfLocalFrameStatement
import Definitions.hex_f5.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGradedClassRepresentativeStatement
import Definitions.hex_52.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopGradedQuotientInjectiveMapStatement
import Definitions.hex_9a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfFormsStatement
import Definitions.hex_a7.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormSumRepresentativeLiftStatement
import Definitions.hex_03.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TaylorDifferentialRepresentativeStatement
import Definitions.hex_7d.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameTaylorClassEqStatement
import Definitions.hex_d9.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFrameDerivationCompatStatement
import Definitions.hex_22.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictMonoSnocPermEqSuccAboveStatement
import Definitions.hex_05.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvProd
import Theorems.hex_78.hex_61.Thm_GlobalTheory_CompanionTheory_ConeLocal_CoefMemCmp_rep_one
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeLocal

theorem GlobalTheory.CompanionTheory.ConeLocal.rep_one {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {m : ℕ} (E : Frame Φ m)
    (σ : ∀ T : C, E.D ⟶ T) (r : ℤ) (w : Idx m m → Φ.A.obj E.D) (cl : CH.H (gr Fil r) m)
    (h : CrystallineSemistableComparison.Pb.Rep (Fil r) (Fil (r + 1)) (fun u => ∑ I : Idx m m, E.form σ I.1 (w I) u) cl) :
    CrystallineSemistableComparison.Pb.Rep (Fil r) (Fil (r + 1)) (E.form σ id (w (I0 m))) cl := by sorry
