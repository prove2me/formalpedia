-- Prove2me | Theorems.hex_85.hex_a7.Thm_GlobalTheory_LidxBaseChange_length_eq_of_residue
-- name    : GlobalTheory.LidxBaseChange.length_eq_of_residue
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:32:17.899264+00:00
-- url     : https://prove2.me/theorems/85a7720f-8a32-522c-911d-389f62b2cda8
-- title:
--   Lidx Base Change: length eq of residue
-- statement:
--   The Lidx Base Change construction uses the length eq of residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeIndexNonzeroIffUnderFieldMap.lean#L12-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LatticeIndexNonzeroIffUnderFieldMap.lean#L12-L43

import Mathlib
import Definitions.hex_29.hex_47.Def_Formalism_QuotientMetricDivisors_Statement
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_1b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeIndexNonzeroIffUnderFieldMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.LidxBaseChange

theorem GlobalTheory.LidxBaseChange.length_eq_of_residue (R O M : Type*) [CommRing R] [CommRing O] [IsLocalRing O] [Algebra R O]
    [AddCommGroup M] [Module R M] [Module O M] [IsScalarTower R O M]
    (h1 : Module.length R (ResidueField O) = 1) : Module.length R M = Module.length O M := by sorry
