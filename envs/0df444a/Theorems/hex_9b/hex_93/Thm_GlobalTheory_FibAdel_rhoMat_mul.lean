-- Prove2me | Theorems.hex_9b.hex_93.Thm_GlobalTheory_FibAdel_rhoMat_mul
-- name    : GlobalTheory.FibAdel.rhoMat_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:40:00.944635+00:00
-- url     : https://prove2.me/theorems/9b934b5c-9153-5667-bf98-c8c7936f9a52
-- title:
--   Fib Adel: rho Mat mul
-- statement:
--   The Fib Adel construction uses the rho Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreActionPreservesAdelicMatrices.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreActionPreservesAdelicMatrices.lean#L42-L44

import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_30.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KronIdentity
import Definitions.hex_ae.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreActionPreservesAdelicMatrices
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
open GlobalTheory GlobalTheory.FibAdel
open Formalism.HermitianLatticesTheory (localization₂)
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.FibAdel.rhoMat_mul {n : ℕ} (la : Fin n → ℕ) (g h : Matrix (Fin n) (Fin n) K) :
    rhoMat la g * rhoMat la h = rhoMat la (h * g) := by sorry
