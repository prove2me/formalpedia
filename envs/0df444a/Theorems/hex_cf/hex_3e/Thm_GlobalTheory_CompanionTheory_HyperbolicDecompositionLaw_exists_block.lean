-- Prove2me | Theorems.hex_cf.hex_3e.Thm_GlobalTheory_CompanionTheory_HyperbolicDecompositionLaw_exists_block
-- name    : GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.exists_block
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:52:51.25647+00:00
-- url     : https://prove2.me/theorems/cf3e3137-a1a2-5bc7-a556-9144aa09a5b4
-- title:
--   Hyperbolic Decomposition Law: exists block
-- statement:
--   The Hyperbolic Decomposition Law construction uses the exists block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabilizerImageNoDualComponent.lean#L107-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabilizerImageNoDualComponent.lean#L107-L124

import Mathlib
import Definitions.hex_4f.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SphericalSplitting_SphericalEisensteinGrowth
import Definitions.hex_a2.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerImageNoDualComponent
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW PositivityTheory.RegularEisensteinLemmas
open GlobalTheory.Core.Rk.SWLaw (zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
variable {D : D7} {T T₀ T' : HSp D} {r : ℕ}

theorem GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.exists_block (d : HypDec T T₀ r) {jT : Matrix (Fin T'.rank) (Fin T.rank) D.host.E}
    {j₀ : Matrix (Fin T'.rank) (Fin T₀.rank) D.host.E} {d' : HypDec T' (zeroSp D) (r + T₀.rank)}
    {ι : GA D T × GA D T₀ →* GA D T'} {m : stab d →* GA D T₀} (hE : IsEmb jT j₀ ι) (hL : IsLag d jT j₀ d')
    (hM : IsLevi0 d m) (p : stab d) : ∃ B : Matrix.GeneralLinearGroup (Fin (r + T₀.rank)) (AE D),
      mt T' (ι ((p : GA D T), m p)) ⬝ d'.jX = d'.jX ⬝ B.1 ∧
      Matrix.GeneralLinearGroup.det B =
        Matrix.GeneralLinearGroup.det (onX d p) * Matrix.GeneralLinearGroup.det (matHom T₀ (m p)) := by sorry
