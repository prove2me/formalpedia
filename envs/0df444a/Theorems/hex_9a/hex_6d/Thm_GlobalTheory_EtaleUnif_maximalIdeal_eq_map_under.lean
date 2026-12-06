-- Prove2me | Theorems.hex_9a.hex_6d.Thm_GlobalTheory_EtaleUnif_maximalIdeal_eq_map_under
-- name    : GlobalTheory.EtaleUnif.maximalIdeal_eq_map_under
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:07:33.568216+00:00
-- url     : https://prove2.me/theorems/9a6d091b-6a79-54bb-8108-6ee6e1efc145
-- title:
--   Etale Unif: maximal Ideal eq map under
-- statement:
--   The Etale Unif construction uses the maximal Ideal eq map under property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealGeneratedByPoly.lean#L70-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIdealGeneratedByPoly.lean#L70-L89

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_7c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealGeneratedByPoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.EtaleUnif
open Polynomial

theorem GlobalTheory.EtaleUnif.maximalIdeal_eq_map_under (B A R : Type) [CommRing B] [CommRing A] [CommRing R]
    [IsLocalRing R] [Algebra B A] [Algebra.Etale B A] [Algebra A R] (q : Ideal A) [q.IsPrime]
    [IsLocalization.AtPrime R q] :
    IsLocalRing.maximalIdeal R = ((q.under B).map (algebraMap B A)).map (algebraMap A R) := by sorry
