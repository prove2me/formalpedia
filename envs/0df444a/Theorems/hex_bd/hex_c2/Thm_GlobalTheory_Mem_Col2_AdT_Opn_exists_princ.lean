-- Prove2me | Theorems.hex_bd.hex_c2.Thm_GlobalTheory_Mem_Col2_AdT_Opn_exists_princ
-- name    : GlobalTheory.Mem.Col2.AdT.Opn.exists_princ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T21:45:01.319096+00:00
-- url     : https://prove2.me/theorems/bdc23908-200b-5d2b-ab7b-9f7d760259a9
-- title:
--   Opn: exists princ
-- statement:
--   The Opn construction uses the exists princ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepLevelContainsDeepCongruenceAtBadPrime.lean#L98-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StepLevelContainsDeepCongruenceAtBadPrime.lean#L98-L148

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_e1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfComponentZeroUnderPrime
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepLevelContainsDeepCongruenceAtBadPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.Opn
open scoped TensorProduct
open Filter Topology
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
attribute [local instance] Algebra.TensorProduct.rightAlgebra rlt_top rlt_isModTop rlt_topRing

theorem GlobalTheory.Mem.Col2.AdT.Opn.exists_princ (σ : E →ₐ[F] E) {n : ℕ} (U : Subgroup (GL (Fin n) 𝒜))
    (hU : IsOpen {x : UPts σ (1 : Matrix (Fin n) (Fin n) E) 𝔸 | (x : GL (Fin n) 𝒜) ∈ U}) :
    ∃ M : ℕ, M ≠ 0 ∧ ∀ z ∈ UPts σ (1 : Matrix (Fin n) (Fin n) E) 𝔸,
      (∀ a b, iA F E (M : E)⁻¹ * ((z : Matrix (Fin n) (Fin n) 𝒜) - 1) a b ∈ Formalism.L2.Herm.intAf F E) → z ∈ U := by sorry
