-- Prove2me | Theorems.hex_a4.hex_e3.Thm_GlobalTheory_KeyRootTw_le_lineDeg_root
-- name    : GlobalTheory.KeyRootTw.le_lineDeg_root
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:42:19.867739+00:00
-- url     : https://prove2.me/theorems/a4e3c922-7627-55b6-8eaf-eea4c50684db
-- title:
--   Key Root Tw: le line Deg root
-- statement:
--   The Key Root Tw construction uses the le line Deg root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdConjDifferentEqZero.lean#L115-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdConjDifferentEqZero.lean#L115-L153

import Mathlib
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_06.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMassSum
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KchMul
import Definitions.hex_c3.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FibreFramesOnModels
import Definitions.hex_79.hex_0a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SupremumOnGoodPlaces
import Definitions.hex_3a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyFamOne
import Definitions.hex_28.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniversalTripleFibreAtFramedPoint
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitSectionThetaKeyRuleWeightFourStatement
import Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeySectionFourthRootPerComponentStatement
import Definitions.hex_dd.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionNormComplexPointsEqTwoPiPowStatement
import Definitions.hex_9e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferentStatement
import Definitions.hex_79.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMemCuspFormsOfBoundedSectionComponentStatement
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdConjDifferentEqZero
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.IndefiniteRowSideFullHecke.ComponentMassSum GlobalTheory.ShFam GlobalTheory.LamT GlobalTheory.KeyFourth GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects
open GlobalTheory GlobalTheory.KeyRootTw

theorem GlobalTheory.KeyRootTw.le_lineDeg_root : ∀ (K E : Type) [Field K] [NumberField K] [Field E] [NumberField E] (m : (E →+* ℂ) → ℕ) (φ : (E →+* ℂ) → (E →+* K)) (g : ℕ) (a : K) (C : (K →+* ℂ) → ℝ), a ≠ 0 → (∀ σ, 0 < C σ) → (∀ σ, |Real.log (C σ)| ≤ 2 * (g : ℝ) * Real.log (2 * Real.pi)) → ∑ τ, m τ = g → -((g : ℝ) * (Real.log (2 * Real.pi) / 2 + lrd E)) ≤ lineDeg (fun σ => (‖σ a‖ * C σ) ^ (-(1 / 4) : ℝ)) (fun w => -(vAdd w a : ℝ) / 4 - ∑ τ, (m τ : ℝ) * (ord_vw w (conjDifferent (φ τ)) : ℝ)) := by sorry
