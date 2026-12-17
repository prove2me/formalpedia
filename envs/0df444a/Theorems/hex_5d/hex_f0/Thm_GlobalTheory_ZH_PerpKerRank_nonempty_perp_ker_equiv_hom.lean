-- Prove2me | Theorems.hex_5d.hex_f0.Thm_GlobalTheory_ZH_PerpKerRank_nonempty_perp_ker_equiv_hom
-- name    : GlobalTheory.ZH.PerpKerRank.nonempty_perp_ker_equiv_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:30:02.629077+00:00
-- url     : https://prove2.me/theorems/5df0af08-2b0d-511a-bd88-17d70aae95ae
-- title:
--   Perp Ker Rank: nonempty perp ker equiv hom
-- statement:
--   The Perp Ker Rank construction uses the nonempty perp ker equiv hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyPerpKerEquivHom.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyPerpKerEquivHom.lean#L18-L47

import Mathlib
import Definitions.hex_31.hex_cb.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsE8ThetaStructure
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyPerpKerEquivHom
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH
open scoped CategoryTheory.Obj
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PerpKerRank

theorem GlobalTheory.ZH.PerpKerRank.nonempty_perp_ker_equiv_hom {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
    {X : Type} [AddCommGroup X]
    (yy : S.Gam →+ X ⧸ (nsmulAddMonoidHom (S.r * S.N) : X →+ X).range) (hs : Function.Surjective yy) :
    Nonempty (S.perp yy.ker ≃+ (X →+ ZMod (S.r * S.N))) := by sorry
