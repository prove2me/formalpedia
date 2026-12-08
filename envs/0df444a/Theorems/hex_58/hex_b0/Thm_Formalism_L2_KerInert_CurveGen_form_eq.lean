-- Prove2me | Theorems.hex_58.hex_b0.Thm_Formalism_L2_KerInert_CurveGen_form_eq
-- name    : Formalism.L2.KerInert.CurveGen.form_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:57:23.19032+00:00
-- url     : https://prove2.me/theorems/58b0a7e7-3141-5e2c-bd5c-d4c247091090
-- title:
--   Curve Gen: form eq
-- statement:
--   The Curve Gen construction uses the form eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HalfTorsionNotMemCmLattice.lean#L253-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/HalfTorsionNotMemCmLattice.lean#L253-L256

import Mathlib
import Definitions.hex_8f.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementCurve
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_14.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticDedekindZeta_LocOdd
import Definitions.hex_91.hex_2a.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HalfTorsionNotMemCmLattice
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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

theorem Formalism.L2.KerInert.CurveGen.form_eq (m k : ℤ) (a : ℕ) (hm : (d : ℤ) + 1 = 4 * m) (hdiv : (a : ℤ) ∣ k * k + k + m) :
    ∃ c₀ : ℤ, 4 * (a : ℤ) * c₀ = (2 * k + 1) ^ 2 + d := by sorry
