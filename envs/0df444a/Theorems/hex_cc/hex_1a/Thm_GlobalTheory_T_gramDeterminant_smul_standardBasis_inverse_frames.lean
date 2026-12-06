-- Prove2me | Theorems.hex_cc.hex_1a.Thm_GlobalTheory_T_gramDeterminant_smul_standardBasis_inverse_frames
-- name    : GlobalTheory.T.gramDeterminant_smul_standardBasis_inverse_frames
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:01:14.670584+00:00
-- url     : https://prove2.me/theorems/cc1af9cc-460c-5fd5-9fa9-5cd2e2206a28
-- title:
--   T: gram Determinant smul standard Basis inverse frames
-- statement:
--   The T construction uses the gram Determinant smul standard Basis inverse frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDeterminantSmulStandardBasisInverseFramesStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDeterminantSmulStandardBasisInverseFramesStatement.lean#L11-L12

import Mathlib
import Definitions.hex_5c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDeterminantSmulStandardBasisInverseFrames
import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_79.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeDeterminantLineTwoHermitianLattices
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDeterminantSmulStandardBasisInverseFramesStatement
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gramDeterminant_smul_standardBasis_inverse_frames : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) (eqv : ι ≃ Fin n) (Y : (K →+* ℂ) → Matrix ι ι ℂ), (∀ σ, (Y σ).det ≠ 0) → ∀ (t : K) (v : InfinitePlace K), (Formalism.HN.gramPl (Pi.basisFun K ι) (fun v => (Y v.embedding)⁻¹) v (fun k => t • (Pi.single (eqv.symm k) 1 : ι → K))).det.re = ‖v.embedding t‖ ^ (2 * n) * ‖(Y v.embedding).det‖ ^ 2 := by sorry
