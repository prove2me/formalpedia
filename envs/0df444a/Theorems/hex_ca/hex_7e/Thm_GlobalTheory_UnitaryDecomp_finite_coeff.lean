-- Prove2me | Theorems.hex_ca.hex_7e.Thm_GlobalTheory_UnitaryDecomp_finite_coeff
-- name    : GlobalTheory.UnitaryDecomp.finite_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:42:12.264951+00:00
-- url     : https://prove2.me/theorems/ca7e314c-068e-58a5-9569-7fde3a7fbdf6
-- title:
--   Unitary Decomp: finite coeff
-- statement:
--   The Unitary Decomp construction uses the finite coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AutFormDefiniteUnitaryEqSumPolynomialMulAutForm.lean#L90-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AutFormDefiniteUnitaryEqSumPolynomialMulAutForm.lean#L90-L97

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DefiniteUnitaryRealApproxAndFiniteInfiniteSplit
import Definitions.hex_54.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RightFiniteMemPoly
import Definitions.hex_91.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AutFormDefiniteUnitaryEqSumPolynomialMulAutForm
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryDecomp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.UnitaryDecomp.finite_coeff {φ : UA E n → ℂ} (hφ : IsAutFormU φ) (l : infSpan φ →ₗ[ℂ] ℂ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : infU E n => fun x : infU E n =>
      l ⟨RU E n (x * k : infU E n) φ, mem_infSpan φ (x * k)⟩)) := by sorry
