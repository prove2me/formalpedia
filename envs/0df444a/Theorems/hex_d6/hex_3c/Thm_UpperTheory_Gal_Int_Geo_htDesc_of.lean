-- Prove2me | Theorems.hex_d6.hex_3c.Thm_UpperTheory_Gal_Int_Geo_htDesc_of
-- name    : UpperTheory.Gal.Int.Geo.htDesc_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:53:07.404182+00:00
-- url     : https://prove2.me/theorems/d63ce80f-4580-5895-a14e-3071f41b7352
-- title:
--   Geo: ht Desc of
-- statement:
--   The Geo construction uses the ht Desc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/PHtDesc.lean#L227-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/PHtDesc.lean#L227-L232

import Mathlib
import Definitions.hex_33.hex_5e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FlagBasis
import Definitions.hex_2a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContConeOfQcqsAffineStatement
import Definitions.hex_08.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistFinitaryStatement
import Definitions.hex_10.hex_72.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PHtDesc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry NumberField GlobalTheory.EtC GlobalTheory.Et TensorProduct Polynomial
open GlobalTheory.GalV (HTower Htot hop galV galTot)
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N
open UpperTheory.Gal UpperTheory.Gal.Int.Geo
open Opposite
noncomputable section
open UpperTheory.Gal.Int.Geo.HeightDescentDirectedColimits

theorem UpperTheory.Gal.Int.Geo.htDesc_of :
    HtDesc := by sorry
