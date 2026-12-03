-- Prove2me | Theorems.hex_cf.hex_a8.Thm_Formalism_MainNotions_N_KLift_finDim_of_lat
-- name    : Formalism.MainNotions.N.KLift.finDim_of_lat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T18:45:15.23691+00:00
-- url     : https://prove2.me/theorems/cfa8ac18-c7c0-539f-87d0-3aa4808964d9
-- title:
--   KLift: fin Dim of lat
-- statement:
--   The KLift construction uses the fin Dim of lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L243-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L243-L250

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module

theorem Formalism.MainNotions.N.KLift.finDim_of_lat {LL Ow : Type} [Field LL] [CommRing Ow] [Algebra Ow LL] {G : Type} [Group G]
    {Qp : Type} [Field Qp] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V] [Module Ow V]
    [IsScalarTower Ow LL V] {ρ : Representation LL G V} (L : Lattice (O := Ow) ρ) : FiniteDimensional LL V := by sorry
