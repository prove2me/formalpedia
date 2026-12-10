-- Prove2me | Theorems.hex_b7.hex_2a.Thm_GlobalTheory_KExpLine_sub_mem_of_hasDerivAt
-- name    : GlobalTheory.KExpLine.sub_mem_of_hasDerivAt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T09:40:20.902779+00:00
-- url     : https://prove2.me/theorems/b72a09ea-dd3e-5156-9bfb-e10b01ad2556
-- title:
--   KExp Line: sub mem of has Deriv At
-- statement:
--   The KExp Line construction uses the sub mem of has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaPairCompactAction.lean#L50-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaPairCompactAction.lean#L50-L109

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_0e.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationIntegralAction
import Definitions.hex_e2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOneParameterInUnitaryArchimedeanMaxCompactStatement
import Definitions.hex_f6.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaPairPolynomialCompactStatement
import Definitions.hex_eb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaPairCompactAction
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.KExpLine
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem GlobalTheory.KExpLine.sub_mem_of_hasDerivAt (S T : Submodule ℂ (SchwartzMap Y ℂ)) [FiniteDimensional ℂ S]
    (c d : ℝ → SchwartzMap Y ℂ) (hc : ∀ u, c u ∈ S) (hd : ∀ t, d t ∈ T)
    (hder : ∀ y t, HasDerivAt (fun u => c u y) (d t y) t) : c 1 - c 0 ∈ T := by sorry
