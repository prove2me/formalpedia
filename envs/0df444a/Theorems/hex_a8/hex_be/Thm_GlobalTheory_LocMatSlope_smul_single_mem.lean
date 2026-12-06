-- Prove2me | Theorems.hex_a8.hex_be.Thm_GlobalTheory_LocMatSlope_smul_single_mem
-- name    : GlobalTheory.LocMatSlope.smul_single_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:02:52.421464+00:00
-- url     : https://prove2.me/theorems/a8beaae3-a22d-5492-9627-9d5d6b8e4d3c
-- title:
--   Loc Mat Slope: smul single mem
-- statement:
--   The Loc Mat Slope construction uses the smul single mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSlopeSqLocalMatricesEqDeterminants.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeSlopeSqLocalMatricesEqDeterminants.lean#L33-L38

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

theorem GlobalTheory.LocMatSlope.smul_single_mem {ι : Type} [Fintype ι] [DecidableEq ι] (A : HeightOneSpectrum (𝓞 K) → Matrix ι ι K)
    (d : 𝓞 K) (hd : ∀ w, IntAt w ((d : K) • A w)) (i : ι) : (d : K) • (Pi.single i 1 : ι → K) ∈ locLat A := by sorry
