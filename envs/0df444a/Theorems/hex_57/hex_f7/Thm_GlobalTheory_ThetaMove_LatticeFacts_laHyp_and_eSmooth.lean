-- Prove2me | Theorems.hex_57.hex_f7.Thm_GlobalTheory_ThetaMove_LatticeFacts_laHyp_and_eSmooth
-- name    : GlobalTheory.ThetaMove.LatticeFacts.laHyp_and_eSmooth
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:55:21.876157+00:00
-- url     : https://prove2.me/theorems/57f78a48-6d9b-576e-9980-61e9803db67d
-- title:
--   Lattice Facts: la Hyp and e Smooth
-- statement:
--   The Lattice Facts construction uses the la Hyp and e Smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalisedFamilyLatticeHypAndSmooth.lean#L56-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalisedFamilyLatticeHypAndSmooth.lean#L56-L76

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_bf.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DeltaNeZero
import Definitions.hex_d1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FieldIsoSelfDualAndPeriodLatticesAgree
import Definitions.hex_51.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticFormIntegralOfSelfDualPeriodLattices
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_bf.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalisedFamilyLatticeHypAndSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.ThetaMove
  GlobalTheory.ThetaMove.SeamMoves Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
noncomputable section
open GlobalTheory GlobalTheory.ThetaMove GlobalTheory.ThetaMove.LatticeFacts

theorem GlobalTheory.ThetaMove.LatticeFacts.laHyp_and_eSmooth : ∀ (D : D7) (X : Fields) (s : Seam D X) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (cD : D.what₂.Tau → ℂ) (a b : ℕ), X.Ok → s.Ok → TaylorLogMetric.IsCurveIdeal D cc → TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ → B.VecP χ → Even a → Even b → (ambOf s B χ cD).LaHyp a b ∅ ∧ (ambOf s B χ cD).ESmooth a b := by sorry
