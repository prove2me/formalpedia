-- Prove2me | Theorems.hex_91.hex_98.Thm_GlobalTheory_IsoMean_integrable_coef
-- name    : GlobalTheory.IsoMean.integrable_coef
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:17:38.102474+00:00
-- url     : https://prove2.me/theorems/91983295-9662-53b0-b6fd-4fb341a8aa20
-- title:
--   Iso Mean: integrable coef
-- statement:
--   The Iso Mean construction uses the integrable coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableThetaMatrixCoeffIsotropicRational.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegrableThetaMatrixCoeffIsotropicRational.lean#L20-L34

import Mathlib
import Definitions.hex_15.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeanXMulStarRat
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_0d.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousThetaMatrixCoeffAlongSandwichStatement
import Definitions.hex_dc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffEqZeroUnlessCharacterTrivialStatement
import Definitions.hex_50.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FinitePartMemCompactOfIsotropicAnnihilatorStatement
import Definitions.hex_6e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaMatrixCoeffRapidDecayRealFunctionalStatement
import Definitions.hex_fb.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RapidDecayAllRealCoordinatesOfFunctionalsStatement
import Definitions.hex_aa.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableAdelicMatrixRapidDecayCompactFiniteStatement
import Definitions.hex_b7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableThetaMatrixCoeffIsotropicRational
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c9.hex_3b.Thm_GlobalTheory_Dec_IsURep_integrable_coef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IsoMean

theorem GlobalTheory.IsoMean.integrable_coef : ∀ (D : D7) (V W : HSp D) (a b : ℕ) (P : Matrix (Fin W.rank) (Fin a) D.host.E) (Q : Matrix (Fin b) (Fin V.rank) D.host.E), P.rank = a → Q.rank = b → (∀ y y' : Mx D a b, symplO V W (GlobalTheory.IsoMean.emb V W P Q y) (GlobalTheory.IsoMean.emb V W P Q y') = 0) → ∀ (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ (μ : Measure (Mx D a b)), μ.IsAddHaarMeasure → ∀ (ν : Measure (WO V W)) (𝓕 : Set (WO V W)), ν.IsAddHaarMeasure → IsAddFundamentalDomain (ratL W V) 𝓕 ν → ∀ G G' : WO V W → ℂ, IsThetaFunO ψ V W G → IsThetaFunO ψ V W G' → Integrable (fun y => ∫ u in 𝓕, heisO ψ V W (GlobalTheory.IsoMean.emb V W P Q y) G u * star (G' u) ∂ν) μ := by sorry
