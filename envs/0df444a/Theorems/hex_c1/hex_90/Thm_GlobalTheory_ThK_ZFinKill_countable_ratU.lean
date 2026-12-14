-- Prove2me | Theorems.hex_c1.hex_90.Thm_GlobalTheory_ThK_ZFinKill_countable_ratU
-- name    : GlobalTheory.ThK.ZFinKill.countable_ratU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-14T05:42:46.90908+00:00
-- url     : https://prove2.me/theorems/c1902ed1-c6d8-5af6-8bf8-35e5bdb0ad9b
-- title:
--   ZFin Kill: countable rat U
-- statement:
--   The ZFin Kill construction uses the countable rat U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralLieDerivativeInvariant.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralLieDerivativeInvariant.lean#L39-L50

import Mathlib
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativePreservesPolynomialStatement
import Definitions.hex_7e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeAlongLineStatement
import Definitions.hex_af.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDerivativeDominatedStatement
import Definitions.hex_31.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHaarRightInvariantStatement
import Definitions.hex_c5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainLineDerivativeIntegralStatement
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLieDerivativeInvariant
import Theorems.hex_27.hex_6b.Thm_GlobalTheory_UnipCT_countable_ratU
import Theorems.hex_7d.hex_97.Thm_GlobalTheory_UnitaryVol_countable_ratU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZFinKill
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] GlobalTheory.ThK.ZFinKill.borelUA

theorem GlobalTheory.ThK.ZFinKill.countable_ratU {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : Countable (ratU σ J) := by sorry
