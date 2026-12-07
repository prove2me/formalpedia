-- Prove2me | Theorems.hex_4e.hex_29.Thm_GlobalTheory_ThK_ZFinDerPol_archMat_inj
-- name    : GlobalTheory.ThK.ZFinDerPol.archMat_inj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:15:56.414672+00:00
-- url     : https://prove2.me/theorems/4e291746-19b1-5cd8-becf-c60fed6eecf3
-- title:
--   ZFin Der Pol: arch Mat inj
-- statement:
--   The ZFin Der Pol construction uses the arch Mat inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralRealLineDerivative.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaIntegralRealLineDerivative.lean#L29-L33

import Mathlib
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_75.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLieDerivativePolynomialFockSeesawStatement
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_a1.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralRealLineDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZFinDerPol
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.ZFinDerPol.archMat_inj (hcm : IsCMExt F E σ) {m : ℕ} (J : Matrix (Fin m) (Fin m) E) {w : InfinitePlace F}
    (τ : EmbOver E w) {g g' : GArch σ J w} (h : GlobalTheory.Orb.archMat σ J τ g = GlobalTheory.Orb.archMat σ J τ g') : g = g' := by sorry
