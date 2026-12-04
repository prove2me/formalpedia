-- Prove2me | Theorems.hex_70.hex_f5.Thm_PositivityTheory_Rg_Rs_l2glue_swap
-- name    : PositivityTheory.Rg.Rs.l2glue.swap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:45:36.989826+00:00
-- url     : https://prove2.me/theorems/70f56831-3b94-5cb0-8616-1931f343aab8
-- title:
--   l2glue: swap
-- statement:
--   The l2glue construction uses the swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/L2Gluing/IntegralLeToReal.lean#L49-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/ExponentialNegativity/L2Gluing/IntegralLeToReal.lean#L49-L89

import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_82.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralEnormSqLe
import Definitions.hex_fc.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TendstoSetLIntegralDiffCompactCovering
import Definitions.hex_9c.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNormSqLeToRealLintegralEnormSq
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_94.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountableSubgroupClosure
import Definitions.hex_d2.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2Gluing_IntegralLeToReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Filter Topology
open scoped ENNReal
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.l2glue
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem PositivityTheory.Rg.Rs.l2glue.swap (μ : Measure (AdelicGLn.AdelicGL K n)) [μ.IsHaarMeasure] (φ : AdelicGLn.AdelicGL K n → ℂ)
    (hφ : Continuous φ) (r : ℕ) (t : ℝ) {D : Set (UPos n r → AdeleRing (𝓞 K) K)}
    (hD : IsCompact D) (hD0 : unipFundamentalDomain K n r ⊆ D) {Q : Set (AdelicGLn.AdelicGL K n)} (hQ : IsCompact Q) :
    ∫⁻ g in Q, ‖An.ctn r φ (An.aR K n r t * g)‖ₑ ^ 2 ∂μ ≤ ∫⁻ x in sset K n r t D Q, ‖φ x‖ₑ ^ 2 ∂μ := by sorry
