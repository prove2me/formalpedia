-- Prove2me | Theorems.hex_c9.hex_b1.Thm_GlobalTheory_T_admissible_family_satisfies_row_estimates
-- name    : GlobalTheory.T.admissible_family_satisfies_row_estimates
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:19:19.221191+00:00
-- url     : https://prove2.me/theorems/c9b1b233-e8c0-5050-918c-0765806cc49b
-- title:
--   T: admissible family satisfies row estimates
-- statement:
--   The T construction uses the admissible family satisfies row estimates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdmissibleFamilySatisfiesRowEstimatesStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdmissibleFamilySatisfiesRowEstimatesStatement.lean#L12-L13

import Mathlib
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdmissibleFamilySatisfiesRowEstimates
import Definitions.hex_bc.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DegenerateConstant
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdmissibleFamilySatisfiesRowEstimatesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.MainNotions.BridgeLemma₂ Formalism.L2.SG.RowsU
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.admissible_family_satisfies_row_estimates : ∀ (eps : ℝ) (Fm : FamP eps) (C1 : ℝ) (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)) (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' C1) (Cg cb Cu cT CT C0 A : ℝ), VanishingOnXAndXPlus.FamilyRowsExist Fm → VanishingOnXAndXPlus.admF6 Fm Cg cb Cu cT CT C0 → VanishingOnXAndXPlus.admF7 Fm Cg cb Cu cT CT C0 → VanishingOnXAndXPlus.admF8 Fm Cg cb Cu cT CT C0 A → VanishingOnXAndXPlus.FamilyWeylDimensionVandermondeQuotient Fm Cg cb Cu cT CT C0 → rows_TiesF Fm C1 X Y → (∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairTermInjective (X x hx i) (Y x hx i u u')) → (∀ x (i : Fm.Ix x) (u u' : (Fm.D x i).what₂.Word), wordPairBetaLattice (Fm.D x i) u u') → ∀ U : UC, UAdm Fm C1 X Y Cg cb Cu cT CT C0 A U → ∀ C ≥ c0U CT A C0 Fm.CGam U, OwnEv Fm fun C' Cl x i => ∀ (hx : Fm.x1 < x) u u', Cnt.Hyp (Fm.D x i) (Fm.L x i) u u' C' Cl Cg cb Cu cT CT C0 A → RowsND (X x hx i) (Y x hx i u u') C ∧ RowsDeg (X x hx i) (Y x hx i u u') C ∧ RowsOne (X x hx i) (Y x hx i u u') C := by sorry
