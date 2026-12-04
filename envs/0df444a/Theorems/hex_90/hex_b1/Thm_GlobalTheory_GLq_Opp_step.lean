-- Prove2me | Theorems.hex_90.hex_b1.Thm_GlobalTheory_GLq_Opp_step
-- name    : GlobalTheory.GLq.Opp.step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:57:35.082659+00:00
-- url     : https://prove2.me/theorems/90b1ee47-988c-50fe-9d01-ced89cb0a859
-- title:
--   Opp: step
-- statement:
--   The Opp construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntertwinerUnipotentInvariant.lean#L372-L419
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntertwinerUnipotentInvariant.lean#L372-L419

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_e5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfIrrCharacterOrthogonalCentralStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement
import Definitions.hex_e2.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraFrobeniusReciprocityStatement
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLnStatement
import Definitions.hex_a2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesCentralIdempotentLawsStatement
import Definitions.hex_78.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelMulOfConstituentStatement
import Definitions.hex_81.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntertwinerUnipotentInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Opp
variable {g : ℕ} [Fact g.Prime] {k l n : ℕ}
open MonoidAlgebra

theorem GlobalTheory.GLq.Opp.step (L : LabelDatum g) (h5 : 5 ≤ g) (hG : Green) (σ : Fin k ⊕ Fin l ≃ Fin n) {W W' : Type}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W'] (ρ : Representation ℂ (Gn g n) W)
    (ρ' : Representation ℂ (Gn g n) W') (T : W →ₗ[ℂ] W')
    (hN : ∀ w, T (ρ.asAlgebraHom (eN g σ) w) = T w)
    (hN' : ∀ w, ρ'.asAlgebraHom (eN g ((Equiv.sumComm _ _).trans σ)) (T w) = T w)
    (hB : ∀ b w, T (ρ.asAlgebraHom (mapDomainAlgHom ℂ ℂ (inB σ) b) w) =
      ρ'.asAlgebraHom (mapDomainAlgHom ℂ ℂ (inB σ) b) (T w))
    (hA : ∀ f f', f ≠ f' → ∀ w, ρ'.asAlgebraHom (mapDomainAlgHom ℂ ℂ (inA σ) (eSerC L k f'))
      (T (ρ.asAlgebraHom (mapDomainAlgHom ℂ ℂ (inA σ) (eSerC L k f)) w)) = 0)
    (f f' : (ZMod g)[X]) (hf : f ≠ f') (w : W) :
    ρ'.asAlgebraHom (eSerC L n f') (T (ρ.asAlgebraHom (eSerC L n f) w)) = 0 := by sorry
