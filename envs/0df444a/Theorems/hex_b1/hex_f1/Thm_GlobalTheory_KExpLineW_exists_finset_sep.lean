-- Prove2me | Theorems.hex_b1.hex_f1.Thm_GlobalTheory_KExpLineW_exists_finset_sep
-- name    : GlobalTheory.KExpLineW.exists_finset_sep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:55:29.020519+00:00
-- url     : https://prove2.me/theorems/b1f14a4e-fd6a-54c3-8823-cce53458d9b8
-- title:
--   KExp Line W: exists finset sep
-- statement:
--   The KExp Line W construction uses the exists finset sep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaPairCompactLineAction.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaPairCompactLineAction.lean#L38-L54

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d6.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolActs
import Definitions.hex_f2.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPairStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DOpMemDStep
import Definitions.hex_59.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsDIffDOp
import Definitions.hex_e5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchOperatorCompactUnitaryW
import Definitions.hex_cb.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacuaSpanFiniteDimensionalDualPairStatement
import Definitions.hex_e6.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalArchimedeanSchwartzFockOperatorStatement
import Definitions.hex_c9.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactArchOperatorPreservesFockVacuaStatement
import Definitions.hex_8e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMaximalCompactIntertwinesFockDerivatiStatement
import Definitions.hex_e6.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaPairCompactLineAction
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
open GlobalTheory GlobalTheory.KExpLineW
variable {α : Type}

theorem GlobalTheory.KExpLineW.exists_finset_sep (C : Submodule ℂ (α → ℂ)) [FiniteDimensional ℂ C] :
    ∃ P : Finset α, ∀ s ∈ C, (∀ y ∈ P, s y = 0) → s = 0 := by sorry
