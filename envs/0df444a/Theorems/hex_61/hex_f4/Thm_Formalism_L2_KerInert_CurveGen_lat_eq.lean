-- Prove2me | Theorems.hex_61.hex_f4.Thm_Formalism_L2_KerInert_CurveGen_lat_eq
-- name    : Formalism.L2.KerInert.CurveGen.lat_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:56:41.987172+00:00
-- url     : https://prove2.me/theorems/61f490e8-4236-54c8-8c63-8f97feb7a630
-- title:
--   Curve Gen: lat eq
-- statement:
--   The Curve Gen construction uses the lat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HalfTorsionNotMemCmLattice.lean#L223-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HalfTorsionNotMemCmLattice.lean#L223-L251

import Mathlib
import Definitions.hex_8f.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCurve
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_14.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_LocOdd
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Theorems.hex_17.hex_bd.Thm_P2M_PI_ClassNumImQ_ZetaNonvanishing__Loc_basis_841a4868ec36
import Theorems.hex_ce.hex_9a.Thm_P2M_PI_ClassNumImQ_ZetaNonvanishing__Loc_coeff_unique_91ff815ab897
import Theorems.hex_78.hex_02.Thm_P2M_PI_ClassNumImQ_ZetaNonvanishing__Loc_om_coe_5fa917f41074

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.CurveGen
open PI.ClassNumImQ.ZetaNonvanishing₂.Loc (om om_coe basis coeff_unique)
variable {d : ℕ} {K : Type} [Field K] [NumberField K] {b : K}

theorem Formalism.L2.KerInert.CurveGen.lat_eq (hq : PI.ClassNumImQ.QuadData d K b) (φ : K →+* ℂ) (hφ : φ b = Complex.I * (Real.sqrt d : ℂ))
    (hd : 0 < d) (cc : Ideal (𝓞 K)) (g a : ℕ) (k : ℤ) (ha : 0 < a)
    (hmem : ∀ x : 𝓞 K, x ∈ cc ↔ ∃ u v : ℤ, x = (g : 𝓞 K) * ((u : 𝓞 K) * a + (v : 𝓞 K) * ((k : 𝓞 K) + om hq)))
    (δ : ℂ) (hl : (g : ℂ) * δ ≠ 0) :
    AddSubgroup.closure {w | ∃ c ∈ cc, w = δ * φ (c : K)} =
      (Formalism.L2.Th1.H.cmL a (2 * k + 1) d ha hd ((g : ℂ) * δ) hl).lattice.toAddSubgroup := by sorry
