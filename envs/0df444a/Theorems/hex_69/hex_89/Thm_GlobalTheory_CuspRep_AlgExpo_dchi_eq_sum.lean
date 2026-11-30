-- Prove2me | Theorems.hex_69.hex_89.Thm_GlobalTheory_CuspRep_AlgExpo_dchi_eq_sum
-- name    : GlobalTheory.CuspRep.AlgExpo.dchi_eq_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:39:24.288755+00:00
-- url     : https://prove2.me/theorems/6989b048-7737-59c5-98f3-08e5762e4de7
-- title:
--   Alg Expo: dchi eq sum
-- statement:
--   The Alg Expo construction uses the dchi eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgebraicHeckeCharOfWeightOfIntegerExpo.lean#L23-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsAlgebraicHeckeCharOfWeightOfIntegerExpo.lean#L23-L36

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_d8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfWeightOfIntegerExpo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.CuspRep GlobalTheory.CuspRep.InfType
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.AlgExpo
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.AlgExpo.dchi_eq_sum (χ : HChar E) (x : Cinf E) : dchi χ x = ∑ φ : E →+* ℂ, expo χ φ * coord φ x := by sorry
