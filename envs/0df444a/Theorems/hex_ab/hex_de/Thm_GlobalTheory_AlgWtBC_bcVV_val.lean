-- Prove2me | Theorems.hex_ab.hex_de.Thm_GlobalTheory_AlgWtBC_bcVV_val
-- name    : GlobalTheory.AlgWtBC.bcVV_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:57:27.004767+00:00
-- url     : https://prove2.me/theorems/abde62bc-1bcc-5873-805e-1125134500d1
-- title:
--   Alg Wt BC: bc VV val
-- statement:
--   The Alg Wt BC construction uses the bc VV val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIrreducibleBaseChangeWeightTensorDualRepOfEmbe.lean#L152-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsIrreducibleBaseChangeWeightTensorDualRepOfEmbe.lean#L152-L152

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue
import Definitions.hex_6a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsotypicFactorOfIsIrreduciblePiFiniteGroups
import Definitions.hex_cf.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContragredientIsIrreducibleFiniteDimensionalStatement
import Definitions.hex_d3.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightTensorRepOfEmbeddingsIsIrreducibleStatement
import Definitions.hex_37.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIrreducibleBaseChangeWeightTensorDualRepOfEmbe
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.AlgWtBC
open Formalism.L2.DIV
variable {K K' : Type} [Field K] [Field K'] [Algebra K K'] {ι : Type} [Fintype ι] {n : ℕ}

theorem GlobalTheory.AlgWtBC.bcVV_val (lam : ι → DomWeight n) (x : K' ⊗[K] VV K lam) : (bcVV lam x : Pol K' ι n) = bcPol lam x := by sorry
