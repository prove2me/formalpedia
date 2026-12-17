-- Prove2me | Theorems.hex_d7.hex_f2.Thm_GlobalTheory_LogBasis_mem_span_of_dvd
-- name    : GlobalTheory.LogBasis.mem_span_of_dvd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:24:18.892484+00:00
-- url     : https://prove2.me/theorems/d7f2d4e6-0482-57b8-9774-8c1ad87ac43a
-- title:
--   Log Basis: mem span of dvd
-- statement:
--   The Log Basis construction uses the mem span of dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldBasisToroidalModelSnc.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLogVectorFieldBasisToroidalModelSnc.lean#L94-L99

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_9b.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularSequenceExtendCoords
import Definitions.hex_3e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLogVectorFieldBasisToroidalModelSnc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LogBasis

theorem GlobalTheory.LogBasis.mem_span_of_dvd {R : Type} [CommRing R] (d : Derivation ℤ R R) {p : R} (h : p ∣ d p) :
    ∀ r ∈ Ideal.span {p}, d r ∈ Ideal.span {p} := by sorry
