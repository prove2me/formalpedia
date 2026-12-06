-- Prove2me | Theorems.hex_77.hex_44.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_exists_bound
-- name    : GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.exists_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:53:27.584481+00:00
-- url     : https://prove2.me/theorems/7744e1ec-ebac-58d8-b2d6-94d556618731
-- title:
--   Hd: exists bound
-- statement:
--   The Hd construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ExistsSchwartzBruhatPiMajorant.lean#L262-L335
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/EisensteinSeries/SiegelEisensteinHalfPlane/SchwartzBruhatMajorants/ExistsSchwartzBruhatPiMajorant.lean#L262-L335

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
import Definitions.hex_aa.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPiStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinUnfold GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
open NumberField.mixedEmbedding
open scoped SchwartzMap Classical
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.exists_bound (w : InfinitePlace k) {F : (ι → 𝔸[k]) → ℂ}
    (hF : F ∈ schwartzBruhatPi k ι) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : {x : ℝ // 0 < x}, ∀ u ∈ normOneFundamentalDomain k,
      (1 ≤ (t : ℝ) → ∑' ξ : {ξ : ι → k // ξ ≠ 0},
        ‖F (((scalC (moduleSection w t * (u : IdeleGroup k)) : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ
          ratV ξ.1)‖ ≤ ((t : ℝ) ^ r)⁻¹ * M) ∧
      ((t : ℝ) ≤ 1 → ∑' ξ : {ξ : ι → k // ξ ≠ 0},
        ‖F (((scalC (moduleSection w t * (u : IdeleGroup k)) : GL ι 𝔸[k]) : Matrix ι ι 𝔸[k]) *ᵥ
          ratV ξ.1)‖ ≤ ((t : ℝ) ^ Fintype.card ι)⁻¹ * M) := by sorry
