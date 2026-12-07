-- Prove2me | Theorems.hex_4f.hex_fc.Thm_PositivityTheory_SiegelWeilFormula_KK_hasDerivAt_translate_nonzero
-- name    : PositivityTheory.SiegelWeilFormula.KK.hasDerivAt_translate_nonzero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:10:11.219307+00:00
-- url     : https://prove2.me/theorems/4ffcf82f-3cda-584f-80ec-eba9eaab30ea
-- title:
--   KK: has Deriv At translate nonzero
-- statement:
--   The KK construction uses the has Deriv At translate nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKkfinTDer.lean#L299-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKkfinTDer.lean#L299-L303

import Definitions.hex_b9.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CharacterQuadraticDerivativeZero
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_de.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKkfinTDer
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ)
variable {d}

theorem PositivityTheory.SiegelWeilFormula.KK.hasDerivAt_translate_nonzero {Φ : d.Fn} (hΦ : Φ ∈ d.sch) {Z : Mx F E d.m d.n} (hZ : At (evI F) Z)
    (ha : Box.nf (d.dd.e (Z * (_root_.PositivityTheory.SiegelWeilFormula.KK.secondFrameColumns d)ᵀ)).1 ≠ 0) (X : Mx F E d.m d.n) :
    HasDerivAt (fun t : ℝ => d.T Φ (X + realAd F t • Z)) (d.T (Box.D (d.dd.e (Z * (_root_.PositivityTheory.SiegelWeilFormula.KK.secondFrameColumns d)ᵀ)) Φ) X) 0 := by sorry
