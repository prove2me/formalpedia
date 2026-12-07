-- Prove2me | Theorems.hex_6e.hex_22.Thm_GlobalTheory_CompanionTheory_MajHeightK_finPart_le_one
-- name    : GlobalTheory.CompanionTheory.MajHeightK.finPart_le_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:52.766687+00:00
-- url     : https://prove2.me/theorems/6e221e38-23ba-5227-aca6-b99eea6f4395
-- title:
--   Maj Height K: fin Part le one
-- statement:
--   The Maj Height K construction uses the fin Part le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImaginaryQuadraticAdelicNormBound.lean#L59-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImaginaryQuadraticAdelicNormBound.lean#L59-L71

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_df.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajHeightK
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.MajHeightK.finPart_le_one (y : Fin 3 → K) (hy : ∀ i, ∃ a : 𝓞 K, (a : K) = y i) :
    ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖Reduction.finComp v (Reduction.ratVec y)‖ ≤ 1 := by sorry
