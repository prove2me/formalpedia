-- Prove2me | Theorems.hex_96.hex_7b.Thm_P2M_GlobalTheory_surjective_and_ker_unit_subscheme__42ef69d5183d
-- name    : P2M_GlobalTheory_surjective_and_ker_unit_subscheme__42ef69d5183d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:12:17.940154+00:00
-- url     : https://prove2.me/theorems/967b8185-930a-57a4-9877-e3961340b8b9
-- title:
--   P2 M Global Theory surjective and ker unit subscheme  42ef69d5183d: P2 M Global Theory surjective and ker unit subscheme  42ef69d5183d
-- statement:
--   The P2 M Global Theory surjective and ker unit subscheme  42ef69d5183d construction uses the P2 M Global Theory surjective and ker unit subscheme  42ef69d5183d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L241-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/EventuallyExistsFiniteSubsetNonzeroLocus.lean#L241-L263

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} {F G : X.Modules}

theorem P2M_GlobalTheory_surjective_and_ker_unit_subscheme__42ef69d5183d (I : X.IdealSheafData) (F : X.Modules)
    [F.IsQuasicoherent] (W : X.affineOpens) :
    Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app F).app W.1) ∧
    LinearMap.ker (appLinear
      ((Scheme.Modules.pullbackPushforwardAdjunction I.subschemeι).unit.app F) W.1) =
        I.ideal W • ⊤ := by sorry

alias «GlobalTheory».«surjective_and_ker_unit_subschemeι» := P2M_GlobalTheory_surjective_and_ker_unit_subscheme__42ef69d5183d
