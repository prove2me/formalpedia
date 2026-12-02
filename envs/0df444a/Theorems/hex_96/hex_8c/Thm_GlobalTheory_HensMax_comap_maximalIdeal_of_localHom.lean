-- Prove2me | Theorems.hex_96.hex_8c.Thm_GlobalTheory_HensMax_comap_maximalIdeal_of_localHom
-- name    : GlobalTheory.HensMax.comap_maximalIdeal_of_localHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:39:10.025275+00:00
-- url     : https://prove2.me/theorems/968c2acc-1b35-5d82-9457-077217539da4
-- title:
--   Hens Max: comap maximal Ideal of local Hom
-- statement:
--   The Hens Max construction uses the comap maximal Ideal of local Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrictHenselizationAtMaximal.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStrictHenselizationAtMaximal.lean#L13-L17

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHenselisation
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStrictHenselisationOfDirectedUnion
import Definitions.hex_56.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IndEtaleComp
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrictHenselizationAtMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open GlobalTheory GlobalTheory.HensMax
open IsLocalRing

theorem GlobalTheory.HensMax.comap_maximalIdeal_of_localHom {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f] : (maximalIdeal S).comap f = maximalIdeal R := by sorry
