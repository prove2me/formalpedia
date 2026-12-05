-- Prove2me | Theorems.hex_5f.hex_88.Thm_GlobalTheory_TwOrbCent_mem_twCent_iff
-- name    : GlobalTheory.TwOrbCent.mem_twCent_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T19:04:11.881302+00:00
-- url     : https://prove2.me/theorems/5f8871f1-cbbc-5460-b863-7badeba656ef
-- title:
--   Tw Orb Cent: mem tw Cent iff
-- statement:
--   The Tw Orb Cent construction uses the mem tw Cent iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerEqMapNormOneTorus.lean#L51-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedCentralizerEqMapNormOneTorus.lean#L51-L88

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_7f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesqAsym
import Definitions.hex_7a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEqMapNormOneTorus
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.TwOrbCent
variable {R : Type} [CommRing R] {a : ℕ}

theorem GlobalTheory.TwOrbCent.mem_twCent_iff (c : R →+* R) (δ t : GL (Fin a) R) :
    t ∈ twCent (thetaGL a c) δ ↔
      ∀ u v, sf c ((δ.val * GlobalTheory.Tw.Phi a R)⁻¹)ᵀ (t.val *ᵥ u) (t.val *ᵥ v) = sf c ((δ.val * GlobalTheory.Tw.Phi a R)⁻¹)ᵀ u v := by sorry
