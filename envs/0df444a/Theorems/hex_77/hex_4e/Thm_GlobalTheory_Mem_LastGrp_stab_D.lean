-- Prove2me | Theorems.hex_77.hex_4e.Thm_GlobalTheory_Mem_LastGrp_stab_D
-- name    : GlobalTheory.Mem.LastGrp.stab_D
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:41:49.206492+00:00
-- url     : https://prove2.me/theorems/774e6ece-bf56-5d23-bb00-e91bfc2a917c
-- title:
--   Last Grp: stab D
-- statement:
--   The Last Grp construction uses the stab D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricFlagBasisVectorEqSingleOfNoExtra.lean#L62-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricFlagBasisVectorEqSingleOfNoExtra.lean#L62-L70

import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_50.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFlagBasisVectorEqSingleOfNoExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LastGrp
open GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {n : ℕ}

theorem GlobalTheory.Mem.LastGrp.stab_D (hd : ∀ a : E, IntAt P a → redP P a = 0 → IntAt P (a / (qOf P : E))) (κ : GLint E n P)
    (D : ℕ → Prop) [DecidablePred D] (h : ∀ l b : Fin n, D l.1 → ¬ D b.1 → redMat κ l b = 0)
    (h' : ∀ l b : Fin n, D l.1 → ¬ D b.1 → redMat κ⁻¹ l b = 0) (x : Sp E n) :
    (∀ l : Fin n, IntAt P (((qOf P : E) ^ (if D l.1 then (1 : ℤ) else 0))⁻¹ * κ.1 x l)) ↔
      ∀ l : Fin n, IntAt P (((qOf P : E) ^ (if D l.1 then (1 : ℤ) else 0))⁻¹ * x l) := by sorry
