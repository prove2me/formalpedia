-- Prove2me | Theorems.hex_7f.hex_45.Thm_GlobalTheory_CartanConjSkew_exists_mat_at
-- name    : GlobalTheory.CartanConjSkew.exists_mat_at
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T23:30:53.475924+00:00
-- url     : https://prove2.me/theorems/7f45426b-41d8-5c09-bd70-d330868f9e85
-- title:
--   Cartan Conj Skew: exists mat at
-- statement:
--   The Cartan Conj Skew construction uses the exists mat at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianCartanInvolutionSystemsConjugateArc.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewHermitianCartanInvolutionSystemsConjugateArc.lean#L24-L33

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_49.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanAdeleCMPrescribedEmbeddingValue
import Definitions.hex_88.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExistsStatement
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_68.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianCartanInvolutionSystemsConjugateArc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.CartanConjSkew
open scoped Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CartanConjSkew.exists_mat_at {σ : E →ₐ[F] E} (hcm : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w)
    {m k : Type} (z : InfinitePlace F → Matrix m k ℂ) :
    ∃ u : Matrix m k (AE F E), At (evI F) u ∧ ∀ w, u.map (piInf (τ w)) = z w := by sorry
