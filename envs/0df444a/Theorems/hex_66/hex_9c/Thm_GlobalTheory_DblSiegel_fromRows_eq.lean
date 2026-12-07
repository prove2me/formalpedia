-- Prove2me | Theorems.hex_66.hex_9c.Thm_GlobalTheory_DblSiegel_fromRows_eq
-- name    : GlobalTheory.DblSiegel.fromRows_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:48:17.87124+00:00
-- url     : https://prove2.me/theorems/669c18c7-01c5-54e3-bcc6-c5f195b32d00
-- title:
--   Dbl Siegel: from Rows eq
-- statement:
--   The Dbl Siegel construction uses the from Rows eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictToSubspaceRight.lean#L149-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictToSubspaceRight.lean#L149-L153

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_e2.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagColsZero
import Definitions.hex_c1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledDarbouxCoordsCompatStatement
import Definitions.hex_19.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryBlockConjugateStatement
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceRight
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.DblSiegel
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblSiegel.fromRows_eq {n d d₁ : ℕ} (ι : Matrix (Fin d) (Fin d₁) (AE F E)) (Z : Matrix (Fin n) (Fin d₁) (AE F E)) :
    Z * (Matrix.fromRows ι ι)ᵀ =
      (Z * (diagCols (Fin d₁) : Matrix (Fin d₁ ⊕ Fin d₁) (Fin d₁) (AE F E))ᵀ) * (Matrix.fromBlocks ι 0 0 ι)ᵀ := by sorry
