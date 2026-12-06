-- Prove2me | Theorems.hex_8d.hex_59.Thm_GlobalTheory_LocMatSlope_log_relIndex
-- name    : GlobalTheory.LocMatSlope.log_relIndex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:02:45.316487+00:00
-- url     : https://prove2.me/theorems/8d59fccd-11ce-5e13-801e-43212b64c8a6
-- title:
--   Loc Mat Slope: log rel Index
-- statement:
--   The Loc Mat Slope construction uses the log rel Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSlopeSqLocalMatricesEqDeterminants.lean#L95-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSlopeSqLocalMatricesEqDeterminants.lean#L95-L151

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_0c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLatticeLatticeOfLocalMatrixFamily
import Definitions.hex_b2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGramFrameEmbeddingMatrixNormOfVectorStatement
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
import Definitions.hex_24.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxSlopeSqLeOfNoShortVector
import Definitions.hex_97.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisLatticeOfInverseAdelicMatrixFamiStatement
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDeterminantSmulStandardBasisInverseFramesStatement
import Definitions.hex_fa.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSlopeSqLocalMatricesEqDeterminants
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.LocMatSlope
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.LocMatSlope.log_relIndex {n : ℕ} (A : HeightOneSpectrum (𝓞 K) → Matrix (Fin n) (Fin n) K) (hA : IsAdelic A)
    (t : 𝓞 K) (ht : t ≠ 0) (hmem : ∀ i, (t : K) • (Pi.single i 1 : Fin n → K) ∈ locLat A) :
    (Function.support fun w => (vAdd w ((t : K) ^ n * (A w).det) : ℝ)).Finite ∧
      ∑ᶠ w, (vAdd w ((t : K) ^ n * (A w).det) : ℝ) * lw K w =
        Real.log ((Submodule.span (𝓞 K) (Set.range fun i => (t : K) • (Pi.single i 1 : Fin n → K))).toAddSubgroup.relIndex
          (locLat A).toAddSubgroup : ℝ) / finrank ℚ K := by sorry
