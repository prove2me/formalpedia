-- Prove2me | Theorems.hex_cf.hex_4d.Thm_P2M_GlobalTheory_GLq_Opp_ser_vanish__8a55db2c7a42
-- name    : P2M_GlobalTheory_GLq_Opp_ser_vanish__8a55db2c7a42
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:24.806749+00:00
-- url     : https://prove2.me/theorems/cf4d17eb-d44b-5bfb-8bee-63b8bee60809
-- title:
--   P2 M Global Theory GLq Opp ser vanish  8a55db2c7a42: P2 M Global Theory GLq Opp ser vanish  8a55db2c7a42
-- statement:
--   The P2 M Global Theory GLq Opp ser vanish  8a55db2c7a42 construction uses the P2 M Global Theory GLq Opp ser vanish  8a55db2c7a42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntertwinerUnipotentInvariant.lean#L318-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntertwinerUnipotentInvariant.lean#L318-L328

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

theorem P2M_GlobalTheory_GLq_Opp_ser_vanish__8a55db2c7a42 (L : LabelDatum g) (h5 : 5 ≤ g) (hG : Green) (σ : Fin k ⊕ Fin l ≃ Fin n)
    (f f₁ f₂ : (ZMod g)[X]) (hf : f ≠ f₁ * f₂) :
    eSerC L n f * mapDomainAlgHom ℂ ℂ (inB σ) (eSerC L l f₂) * mapDomainAlgHom ℂ ℂ (inA σ) (eSerC L k f₁) *
      eN g σ = 0 := by sorry

alias «GlobalTheory».«GLq».«Opp».«ser_vanish'» := P2M_GlobalTheory_GLq_Opp_ser_vanish__8a55db2c7a42
