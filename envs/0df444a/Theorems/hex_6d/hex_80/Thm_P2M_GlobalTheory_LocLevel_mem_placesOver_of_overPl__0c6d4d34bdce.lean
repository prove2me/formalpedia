-- Prove2me | Theorems.hex_6d.hex_80.Thm_P2M_GlobalTheory_LocLevel_mem_placesOver_of_overPl__0c6d4d34bdce
-- name    : P2M_GlobalTheory_LocLevel_mem_placesOver_of_overPl__0c6d4d34bdce
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:42:45.644604+00:00
-- url     : https://prove2.me/theorems/6d80ee03-418d-55f2-8cdd-e60aa1fd7d03
-- title:
--   P2 M Global Theory Loc Level mem places Over of over Pl  0c6d4d34bdce: P2 M Global Theory Loc Level mem places Over of over Pl  0c6d4d34bdce
-- statement:
--   The P2 M Global Theory Loc Level mem places Over of over Pl  0c6d4d34bdce construction uses the P2 M Global Theory Loc Level mem places Over of over Pl  0c6d4d34bdce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceCompactOpenMembership.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SplitPlaceCompactOpenMembership.lean#L9-L15

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitExEveryDatum
import Definitions.hex_f5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideMultiplicityFamily
import Definitions.hex_97.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceCompactOpenMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.LocLevel

theorem P2M_GlobalTheory_LocLevel_mem_placesOver_of_overPl__0c6d4d34bdce {D : D7} {p : ℕ} {w w' : PlE D.host}
    {v : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E))} (hw : NG.OverPl w v) (hw' : NG.OverPl w' v)
    (h : w' ∈ placesOver D.host.E p) : w ∈ placesOver D.host.E p := by sorry

alias «GlobalTheory».«LocLevel».«mem_placesOver_of_overPl'» := P2M_GlobalTheory_LocLevel_mem_placesOver_of_overPl__0c6d4d34bdce
