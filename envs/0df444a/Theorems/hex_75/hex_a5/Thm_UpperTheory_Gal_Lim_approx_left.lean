-- Prove2me | Theorems.hex_75.hex_a5.Thm_UpperTheory_Gal_Lim_approx_left
-- name    : UpperTheory.Gal.Lim.approx_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:24:53.610386+00:00
-- url     : https://prove2.me/theorems/75a5447d-b7bc-5a27-ba9a-623368b84e6b
-- title:
--   Lim: approx left
-- statement:
--   The Lim construction uses the approx left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TraceLimits/SlopeTestRemainingChoices.lean#L30-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TraceLimits/SlopeTestRemainingChoices.lean#L30-L48

import Definitions.hex_cd.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LimWU4OfLimWU3
import Definitions.hex_d3.hex_36.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SatWDCharPolChars
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApartOfNotMem
import Definitions.hex_70.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueSplitPlaceComponentDefiniteUnitary
import Definitions.hex_04.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesSatakeParameters
import Definitions.hex_6d.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TraceLimits_SlopeTestRemainingChoices
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.Published GlobalTheory.AboveL GlobalTheory.CongL
open Polynomial
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Lim

theorem UpperTheory.Gal.Lim.approx_left {k J J' I : Type} [NormedField k] [IsUltrametricDist k] {θ : J → k} {θ' : J' → k} {η : I → J → k}
    {η' : I → J' → k} {A : Set I} (h : PolyApprox (Sum.elim θ θ') ((fun i => Sum.elim (η i) (η' i)) '' A)) :
    PolyApprox θ (η '' A) := by sorry
