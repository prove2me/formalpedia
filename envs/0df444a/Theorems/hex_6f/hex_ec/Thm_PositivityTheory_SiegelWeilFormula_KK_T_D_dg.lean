-- Prove2me | Theorems.hex_6f.hex_ec.Thm_PositivityTheory_SiegelWeilFormula_KK_T_D_dg
-- name    : PositivityTheory.SiegelWeilFormula.KK.T_D_dg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:42:50.81147+00:00
-- url     : https://prove2.me/theorems/6fec885d-3fe4-56db-ac68-b84b54a4c1f0
-- title:
--   KK: T D dg
-- statement:
--   The KK construction uses the T D dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L404-L451
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/KFiniteVectors/CharacterQuadraticDerivativeZero.lean#L404-L451

import Definitions.hex_a4.hex_87.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_KFinOfMem
import Definitions.hex_80.hex_9f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsGauss
import Definitions.hex_b9.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CharacterQuadraticDerivativeZero
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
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
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : SD σ)
variable {d}

theorem PositivityTheory.SiegelWeilFormula.KK.T_D_dg {Φ : d.Fn} (hΦ : Φ ∈ d.sch) {Z : Mx F E d.m d.n} (hZ : At (evI F) Z) (X : Mx F E d.m d.n) :
    d.T (Box.D (d.dd.e (Z * (dg d)ᵀ)) Φ) X = (-(2 * Real.pi * Complex.I) * (mZ d Z X : ℂ)) * d.T Φ X := by sorry
