-- Prove2me | Theorems.hex_5b.hex_2f.Thm_GlobalTheory_KernelSeminorm_absFin_mul_mul_le
-- name    : GlobalTheory.KernelSeminorm.absFin_mul_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:33:49.931801+00:00
-- url     : https://prove2.me/theorems/5b2f11eb-ca83-5b71-8008-36e9d2e38a89
-- title:
--   Kernel Seminorm: abs Fin mul mul le
-- statement:
--   The Kernel Seminorm construction uses the abs Fin mul mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ThetaGrowthOfThetaSquareIntegrable.lean#L94-L101

import Mathlib
import Definitions.hex_03.hex_8a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaKernelGrowth
import Definitions.hex_97.hex_d5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HermitianSymplecticScalars
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain
open scoped Topology Pointwise ENNReal NNReal TensorProduct
open GlobalTheory GlobalTheory.KernelSeminorm
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.AdelicU.HeightProper
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.KernelSeminorm.absFin_mul_mul_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (a : GL m (AF F ⊗[F] E))
    (b : GL n (AF F ⊗[F] E)) (u : Matrix m n (AF F ⊗[F] E)) (v : HeightOneSpectrum (𝓞 F))
    (hu : ∀ i j, absFin F v (compFin F E v (u i j)) ≤ 1) (i : m) (j : n) :
    absFin F v (compFin F E v ((a.1 * u * b.1) i j)) ≤ htFin F v (bc (compFin F E v) a) * htFin F v (bc (compFin F E v) b) := by sorry
