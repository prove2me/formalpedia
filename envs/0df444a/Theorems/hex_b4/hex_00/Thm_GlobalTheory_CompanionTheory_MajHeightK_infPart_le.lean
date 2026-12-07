-- Prove2me | Theorems.hex_b4.hex_00.Thm_GlobalTheory_CompanionTheory_MajHeightK_infPart_le
-- name    : GlobalTheory.CompanionTheory.MajHeightK.infPart_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:55.493368+00:00
-- url     : https://prove2.me/theorems/b4006919-41af-5d0d-9033-636a42eb10a4
-- title:
--   Maj Height K: inf Part le
-- statement:
--   The Maj Height K construction uses the inf Part le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImaginaryQuadraticAdelicNormBound.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ImaginaryQuadraticAdelicNormBound.lean#L37-L50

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

theorem GlobalTheory.CompanionTheory.MajHeightK.infPart_le (h2 : Module.finrank ℚ K = 2) (hc : IsTotallyComplex K)
    (w : InfinitePlace K) (y : Fin 3 → K) :
    ∏ w' : InfinitePlace K,
        Reduction.euclidNorm (Reduction.infComp w' (Reduction.ratVec y)) ^ w'.mult
      ≤ (∑ i, w (y i)) ^ 2 := by sorry
