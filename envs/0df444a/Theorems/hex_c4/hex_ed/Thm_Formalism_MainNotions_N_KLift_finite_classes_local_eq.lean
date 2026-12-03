-- Prove2me | Theorems.hex_c4.hex_ed.Thm_Formalism_MainNotions_N_KLift_finite_classes_local_eq
-- name    : Formalism.MainNotions.N.KLift.finite_classes_local_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:45:16.408184+00:00
-- url     : https://prove2.me/theorems/c4ed0e5b-7e3e-59eb-92ac-9f6edb8b3196
-- title:
--   KLift: finite classes local eq
-- statement:
--   The KLift construction uses the finite classes local eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L338-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesLocalEq.lean#L338-L346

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)

theorem Formalism.MainNotions.N.KLift.finite_classes_local_eq {n : ℕ} (hn : K.plOf i dc n ∈ placesOver D.host.E (D.nd.l i)) {V M : Type} [AddCommGroup V]
    [Module (FractionRing (D.nd.O i)) V] [Module (D.nd.O i) V] [IsScalarTower (D.nd.O i) (FractionRing (D.nd.O i)) V]
    [AddCommGroup M] [Module (D.nd.O i) M]
    (ρ : Representation (D.nd.O i) ↥(Γn i dc n) V) (ρM : Representation (D.nd.O i) ↥(Γn i dc n) M)
    (φ : M →ₗ[D.nd.O i] V) :
    finiteClassesCocyclesMap i dc n ρ ρM φ = finiteClassesModel (eK (D.nbr i _ hn)) (Br.PD D.loc D.nbr i _ hn) (Br.iota D.nbr i _ hn) ρ ρM φ := by sorry
