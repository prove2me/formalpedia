-- Prove2me | Theorems.hex_cd.hex_55.Thm_GlobalTheory_MetaplecticScalarDeriv_lintegral_sq_eq
-- name    : GlobalTheory.MetaplecticScalarDeriv.lintegral_sq_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:42:01.309323+00:00
-- url     : https://prove2.me/theorems/cd555c7e-2a0e-5374-aa81-83ed9db4a73d
-- title:
--   Metaplectic Scalar Deriv: lintegral sq eq
-- statement:
--   The Metaplectic Scalar Deriv construction uses the lintegral sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzOneParameterGroupFormula.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzOneParameterGroupFormula.lean#L25-L29

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_24.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHasDerivAtZeroOfMapAddMulStatement
import Definitions.hex_01.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoSlopeMetaplecticLiftSchwartzStatement
import Definitions.hex_42.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzUnitaryIntertwinerScalarStatement
import Definitions.hex_9b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzOneParameterGroupFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.MetaplecticScalarDeriv
open MeasureTheory Filter Topology GlobalTheory.RealWeil

theorem GlobalTheory.MetaplecticScalarDeriv.lintegral_sq_eq (l : Type) [Fintype l] (f : Sch l) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 = eLpNorm (⇑(f.toLp 2 : L2 l)) 2 volume ^ 2 := by sorry
