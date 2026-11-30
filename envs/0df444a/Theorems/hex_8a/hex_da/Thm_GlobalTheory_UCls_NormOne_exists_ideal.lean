-- Prove2me | Theorems.hex_8a.hex_da.Thm_GlobalTheory_UCls_NormOne_exists_ideal
-- name    : GlobalTheory.UCls.NormOne.exists_ideal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:11:40.520816+00:00
-- url     : https://prove2.me/theorems/8ada8af4-4624-508d-9e81-19c946de35c1
-- title:
--   Norm One: exists ideal
-- statement:
--   The Norm One construction uses the exists ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleQuadraticExistsUnitEqMulSg.lean#L96-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteAdeleQuadraticExistsUnitEqMulSg.lean#L96-L152

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_70.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIdempotentIsUnitOneAddOrSubAdele
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_04.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleQuadraticExistsUnitEqMulSg
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.NormOne
open NumberField IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct nonZeroDivisors
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UCls.NormOne.exists_ideal (z w : RA F E) (hzw : z * w = 1)
    (hz : z ∈ hat1 F (Set.range (algebraMap (𝓞 E) E))) :
    ∃ I : (Ideal (𝓞 E))⁰, (∀ x ∈ (I : Ideal (𝓞 E)), w * (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (x : E) ∈
        hat1 F (Set.range (algebraMap (𝓞 E) E))) ∧
      ∃ x ∈ (I : Ideal (𝓞 E)), ∃ e ∈ (I : Ideal (𝓞 E)), ∃ h ∈ hat1 F (Set.range (algebraMap (𝓞 E) E)),
        z = (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (x : E) +
          (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (e : E) * h := by sorry
