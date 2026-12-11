-- Prove2me | Theorems.hex_6a.hex_fb.Thm_GlobalTheory_FormalOrigin_evO_constO
-- name    : GlobalTheory.FormalOrigin.evO_constO
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T16:03:37.041452+00:00
-- url     : https://prove2.me/theorems/6afb3c7b-e029-576c-ae86-71e9d325a58a
-- title:
--   Formal Origin: ev O const O
-- statement:
--   The Formal Origin construction uses the ev O const O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupSchemeStalkEvalAtOriginOriginStalkConstants.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupSchemeStalkEvalAtOriginOriginStalkConstants.lean#L14-L30

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b4.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeStalkEvalAtOriginOriginStalkConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.Heat GlobalTheory.FormalOrigin
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FormalOrigin

theorem GlobalTheory.FormalOrigin.evO_constO (R : Type) [CommRing R] [IsLocalRing R] (G : Over (Sp R)) [GrpObj G] (r : R) :
    evO G (constO G r) = r := by sorry
