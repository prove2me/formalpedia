-- Prove2me | Theorems.hex_4d.hex_f4.Thm_GlobalTheory_MixWSiegel_actB_vecMulVec_diag
-- name    : GlobalTheory.MixWSiegel.actB_vecMulVec_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:32:30.888753+00:00
-- url     : https://prove2.me/theorems/4df42990-f0ed-5f91-9e90-5af82eaa24b9
-- title:
--   Mix WSiegel: act B vec Mul Vec diag
-- statement:
--   The Mix WSiegel construction uses the act B vec Mul Vec diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionArchimedean.lean#L48-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionArchimedean.lean#L48-L68

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantFormStatement
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerPreservesAdelicSchwartz
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsAdaptedPlaneStatement
import Definitions.hex_a6.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneInductionStatement
import Definitions.hex_cb.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedRestrictionCompatStatement
import Definitions.hex_48.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedRestrictionCompatAltBis
import Definitions.hex_9a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompGlInvHaarStatement
import Definitions.hex_6f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionArchimedean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixWSiegel

theorem GlobalTheory.MixWSiegel.actB_vecMulVec_diag {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n a : ℕ} {J : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)} (p : UG (cA σ) J)
    (t : GL (Fin n) (AE F E))
    (hpt : ((p : GL (Fin n ⊕ Fin n) (AE F E)) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)) * diagCols (Fin n) =
      diagCols (Fin n) * (t : Matrix (Fin n) (Fin n) (AE F E))) (u : Fin a → AE F E) (y : Fin n → AE F E) :
    actB (cA σ) p (Matrix.vecMulVec u (Sum.elim ((((t⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E))) *ᵥ y)
      ((((t⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E))) *ᵥ y))) = Matrix.vecMulVec u (Sum.elim y y) := by sorry
