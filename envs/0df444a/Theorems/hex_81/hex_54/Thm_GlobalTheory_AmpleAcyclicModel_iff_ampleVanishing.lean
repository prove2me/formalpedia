-- Prove2me | Theorems.hex_81.hex_54.Thm_GlobalTheory_AmpleAcyclicModel_iff_ampleVanishing
-- name    : GlobalTheory.AmpleAcyclicModel.iff_ampleVanishing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T19:27:30.523684+00:00
-- url     : https://prove2.me/theorems/8154be67-06bf-5d7e-8df8-5cc8c4890788
-- title:
--   Ample Acyclic Model: iff ample Vanishing
-- statement:
--   The Ample Acyclic Model construction uses the iff ample Vanishing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IffAmpleVanishing.lean#L62-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IffAmpleVanishing.lean#L62-L66

import Mathlib
import Definitions.hex_72.hex_96.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianAmpleAcyclic_f14d41647592b328
import Definitions.hex_b3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleLineBundleRelativelyAcyclic
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_64.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IffAmpleVanishing_932a67836d85ffee
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxForm (IsRelAcyclic)
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.RelAcyclicAmple
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpleAcyclicModel

theorem GlobalTheory.AmpleAcyclicModel.iff_ampleVanishing : GlobalTheory.Published.AbelianAmpleAcyclic ↔ GlobalTheory.Published.AmpleVanishing := by sorry
