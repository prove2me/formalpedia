-- Prove2me | Theorems.hex_66.hex_d6.Thm_GlobalTheory_AmpleAcyclicModel_hyp_ell
-- name    : GlobalTheory.AmpleAcyclicModel.hyp_ell
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:28:02.556145+00:00
-- url     : https://prove2.me/theorems/66d62a83-a49a-5b1a-aadd-be60cfab37e2
-- title:
--   Ample Acyclic Model: hyp ell
-- statement:
--   The Ample Acyclic Model construction uses the hyp ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IffAmpleVanishing.lean#L68-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/IffAmpleVanishing.lean#L68-L73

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

theorem GlobalTheory.AmpleAcyclicModel.hyp_ell {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] (W : WeierstrassCurve R) [W.IsElliptic] :
    IsLocallyNoetherian (Sp R) ∧ ConnectedSpace (Sp R) ∧ IsAbelianScheme (WeierstrassCurve.ellPolAV W).A ∧
      (WeierstrassCurve.ellPolAV W).g = 1 ∧ (WeierstrassCurve.ellPolAV W).L.IsLB ∧
      Out.RelAmple (WeierstrassCurve.ellPolAV W).A (WeierstrassCurve.ellPolAV W).L := by sorry
