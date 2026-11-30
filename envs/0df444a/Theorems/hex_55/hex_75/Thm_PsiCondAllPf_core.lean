-- Prove2me | Theorems.hex_55.hex_75.Thm_PsiCondAllPf_core
-- name    : PsiCondAllPf.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:11:28.578215+00:00
-- url     : https://prove2.me/theorems/5575d394-3dfc-49aa-9abd-1bafa1d5573d
-- title:
--   Psi Cond All Pf: core
-- statement:
--   The Psi Cond All Pf construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L150-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/PsiCondAll.lean#L150-L231

import Mathlib
import Definitions.hex_e7.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_TypedLoc
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_d2.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EmbeddingTraceSumAlt_NormUnitsOfCalculation
import Definitions.hex_67.hex_d0.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_PsiCondAll
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct nonZeroDivisors
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Formalism.MainNotions.S
open PsiCondAllPf
variable (I : AutInst)

theorem PsiCondAllPf.core (psiEf : I.E ⊗[I.F] Af I.F → ℂ)
    (hadd : ∀ x y, psiEf (x + y) = psiEf x * psiEf y)
    (hint : ∀ x ∈ IntAf I.F I.E, psiEf x = 1)
    (hrat : ∀ x : I.E, psiEf (Formalism.UG.inclE (F := I.F) (Af I.F) x) * Formalism.L2.SG.HidaSetting.psiEinf I x = 1)
    (g : ℕ) (ew : I.E ⊗[I.F] Af I.F) (v : HeightOneSpectrum (𝓞 I.F))
    (htr : Formalism.L2.SG.Pf.TypedLoc.trV I v (Formalism.UG.prV (E := I.E) v ew) = 1)
    (hg : v.valuation I.F ((g : ℕ) : I.F) = WithZero.exp (-1 : ℤ))
    (hun : Algebra.IsUnramifiedAt ℤ v.asIdeal) :
    ∃ o ∈ v.adicCompletionIntegers I.F,
      psiEf (Formalism.L2.SG.HidaSetting.divN I g (ew * ((1 : I.E) ⊗ₜ[I.F] Formalism.UG.P.afsplitI v o))) ≠ 1 := by sorry
