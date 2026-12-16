-- Prove2me | Theorems.hex_a2.hex_4e.Thm_GlobalTheory_ThetaRightTranslate_countable_ratU
-- name    : GlobalTheory.ThetaRightTranslate.countable_ratU
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:35:24.689759+00:00
-- url     : https://prove2.me/theorems/a24eab86-dad4-543d-96a7-4ff0180cc109
-- title:
--   Theta Right Translate: countable rat U
-- statement:
--   The Theta Right Translate construction uses the countable rat U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralArchimedeanInvariant.lean#L89-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralArchimedeanInvariant.lean#L89-L94

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_9c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantHaarAdelicUnitaryGroupHermiti
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetGramOfHermitianSelfDualLatticeSpace
import Definitions.hex_24.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianFormFiniteZerosOnLineCmExt
import Definitions.hex_e5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralArchimedeanInvariant
import Theorems.hex_7d.hex_97.Thm_GlobalTheory_UnitaryVol_countable_ratU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThetaRightTranslate
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThetaRightTranslate.countable_ratU (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) : Countable (ratU σ J) := by sorry
