-- Prove2me | Theorems.hex_6b.hex_9c.Thm_UpperTheory_Gal_Mod_liesOp
-- name    : UpperTheory.Gal.Mod.liesOp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:58:30.050503+00:00
-- url     : https://prove2.me/theorems/6b9cd654-7b39-55f5-9a92-0f8293537a53
-- title:
--   Mod: lies Op
-- statement:
--   The Mod construction uses the lies Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PLiesOp.lean#L80-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/BasicOpenSections/PLiesOp.lean#L80-L173

import Definitions.hex_39.hex_50.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PlaceData
import Definitions.hex_c7.hex_2d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TranscendenceTraces_AllHolds
import Definitions.hex_20.hex_56.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_BasicOpenSections_PLiesOp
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
open UpperTheory.Gal.TranscendenceTraces (Wt trHQ gp fib IsWt)
open UpperTheory.Gal UpperTheory.Gal.Mod UpperTheory.Gal.Int.Geo
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory.Gal.Mod.LiesOverOperations

theorem UpperTheory.Gal.Mod.liesOp :
    HopOp → OpCover → LiesOp := by sorry
