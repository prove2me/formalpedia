-- Prove2me | Theorems.hex_8b.hex_ab.Thm_GlobalTheory_T_isGrpPullback_genericFibre_fractionFieldMap
-- name    : GlobalTheory.T.isGrpPullback_genericFibre_fractionFieldMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:14:05.331526+00:00
-- url     : https://prove2.me/theorems/8bab111f-e9bd-5976-bd01-21364cd5c743
-- title:
--   T: is Grp Pullback generic Fibre fraction Field Map
-- statement:
--   The T construction uses the is Grp Pullback generic Fibre fraction Field Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGrpPullbackGenericFibreFractionFieldMapStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsGrpPullbackGenericFibreFractionFieldMapStatement.lean#L10-L11

import Mathlib
import Definitions.hex_91.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenericFibreFractionFieldMap
import Definitions.hex_d2.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracMapAlgebraMap
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackGenericFibreFractionFieldMapStatement
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum GlobalTheory.Mum.GenDesc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isGrpPullback_genericFibre_fractionFieldMap : ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (ρ : R →+* R') (hρ : Function.Injective ρ) (G' : Over (Sp R')) [GrpObj G'] (G : Over (Sp R)) [GrpObj G] (β : G'.left ⟶ G.left) (h : IsGrpPullback G' G (spMap ρ) β), IsGrpPullback ((Over.pullback (jK R')).obj G') ((Over.pullback (jK R)).obj G) (spMap (fracMap ρ hρ)) (genMap hρ β h.1.w) := by sorry
