-- Prove2me | Theorems.hex_9d.hex_2f.Thm_UpperTheory_Gal_Mod_bcEx
-- name    : UpperTheory.Gal.Mod.bcEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:58:30.343555+00:00
-- url     : https://prove2.me/theorems/9d2f3b0c-bb91-5def-938e-0454aaaa1d9f
-- title:
--   Mod: bc Ex
-- statement:
--   The Mod construction uses the bc Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/EtOfRestrict.lean#L53-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/EtOfRestrict.lean#L53-L84

import Definitions.hex_39.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PlaceData
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
import Definitions.hex_80.hex_23.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_EtOfRestrict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et NumberField IsDedekindDomain TensorProduct
open GlobalTheory.GalV (HTower Htot hop galV Splits IsCorrOp IsGalois pullTot)
open UpperTheory.Gal.TranscendenceTraces (Wt trHQ)
open UpperTheory.Gal UpperTheory.Gal.Mod UpperTheory.Gal.Int.Geo
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory.Gal.Mod.BaseChangeExamples

theorem UpperTheory.Gal.Mod.bcEx :
    BCEx := by sorry
