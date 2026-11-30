-- Prove2me | Theorems.hex_a6.hex_3f.Thm_GlobalTheory_OverCompare_inv_mul_mulVec
-- name    : GlobalTheory.OverCompare.inv_mul_mulVec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:05:01.761471+00:00
-- url     : https://prove2.me/theorems/a63f56d5-c747-5539-b6ab-9c4a1ba5aef8
-- title:
--   Over Compare: inv mul mul Vec
-- statement:
--   The Over Compare construction uses the inv mul mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L332-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuedAlgebraMapLtOneIff.lean#L332-L334

import Mathlib
import Definitions.hex_6b.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SplittingProjection
import Definitions.hex_04.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_OverPlaceIntegralForm
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsGlobalUniformizerResidueRepresentatives
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_93.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuedAlgebraMapLtOneIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OverCompare
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {K : Type} [Field K] {O : ValuationSubring K} {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.OverCompare.inv_mul_mulVec (b : GL n K) (x : n → K) :
    ((b⁻¹ : GL n K) : Matrix n n K) *ᵥ ((b : Matrix n n K) *ᵥ x) = x := by sorry
