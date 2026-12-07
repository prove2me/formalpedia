-- Prove2me | Theorems.hex_64.hex_24.Thm_GlobalTheory_UnitaryClasses_SgnConj_sgnOn_conj
-- name    : GlobalTheory.UnitaryClasses.SgnConj.sgnOn_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:20:00.47287+00:00
-- url     : https://prove2.me/theorems/64244e0d-7953-5386-840b-1e40f3d48fc7
-- title:
--   Sgn Conj: sgn On conj
-- statement:
--   The Sgn Conj construction uses the sgn On conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SesquilinearDetOrdSignOnKernelConjGL.lean#L137-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SesquilinearDetOrdSignOnKernelConjGL.lean#L137-L155

import Definitions.hex_b6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CTUnitsLeft
import Definitions.hex_62.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SesquilinearDetOrdSignOnKernelConjGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.UnitaryClasses
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.UnitaryClasses GlobalTheory.UnitaryClasses.SgnConj
variable {K : Type} [Field K]

theorem GlobalTheory.UnitaryClasses.SgnConj.sgnOn_conj : ∀ (K : Type) [Field K] [Valued K (WithZero (Multiplicative ℤ))] (σ : K →+* K),
    (∀ x, Valued.v (σ x) = Valued.v x) → ∀ (n : ℕ) (Q : K[X]) (a k : GL (Fin n) K),
    sgnOn σ 1 Q (k⁻¹ * a * k).val = sgnOn σ (cT σ (k⁻¹).val * (k⁻¹).val) Q a.val := by sorry
