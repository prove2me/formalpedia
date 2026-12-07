-- Prove2me | Theorems.hex_aa.hex_7f.Thm_UpperTheory_Gal_G3_jLowCov
-- name    : UpperTheory.Gal.G3.jLowCov
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:12:01.19836+00:00
-- url     : https://prove2.me/theorems/aa7f1d54-402f-594a-82da-3cb57bf62f40
-- title:
--   G3: j Low Cov
-- statement:
--   The G3 construction uses the j Low Cov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/JLowCov.lean#L90-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/JLowCov.lean#L90-L132

import Definitions.hex_a1.hex_27.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_CoverLowOfCov
import Definitions.hex_59.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_JLowCov
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et GlobalTheory.GalV UpperTheory.Gal.G3
open NumberField IsDedekindDomain UpperTheory.Gal.Int.Geo PositivityTheory.AutomorphicGaloisHodgeTate.G8
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
universe u v
set_option maxHeartbeats 4000000

theorem UpperTheory.Gal.G3.jLowCov :
    GalClosD → BcSplits → BcGal → GenIso → ModBc → LowCov := by sorry
