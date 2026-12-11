-- Prove2me | Theorems.hex_c8.hex_f6.Thm_GlobalTheory_InvAlg_map_algebraMap_le
-- name    : GlobalTheory.InvAlg.map_algebraMap_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:58:27.930391+00:00
-- url     : https://prove2.me/theorems/c8f69577-c9e5-54b8-9f08-55358cc0c162
-- title:
--   Inv Alg: map algebra Map le
-- statement:
--   The Inv Alg construction uses the map algebra Map le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPowCompAdicCompletionMapToQuotientPow.lean#L54-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPowCompAdicCompletionMapToQuotientPow.lean#L54-L56

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_62.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPowCompAdicCompletionMapToQuotientPow
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvAlg

theorem GlobalTheory.InvAlg.map_algebraMap_le {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B']
    (g : B →ₐ[A] B') (J : Ideal A) : (J.map (algebraMap A B)).map (g : B →+* B') ≤ J.map (algebraMap A B') := by sorry
