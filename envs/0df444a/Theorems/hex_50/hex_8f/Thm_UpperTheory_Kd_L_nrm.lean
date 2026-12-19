-- Prove2me | Theorems.hex_50.hex_8f.Thm_UpperTheory_Kd_L_nrm
-- name    : UpperTheory.Kd.L.nrm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T17:35:27.87601+00:00
-- url     : https://prove2.me/theorems/508f059d-f9d7-5955-a0f4-02ca8b17789f
-- title:
--   L: nrm
-- statement:
--   The L construction uses the nrm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/IsDlDivM.lean#L57-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/SiegelFixedPoints/IsDlDivM.lean#L57-L91

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_f8.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLogDerivQExpansionModPrimePowSlashTPow
import Definitions.hex_8e.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsDlDivM
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_0e.hex_4a.Thm_PI_UnitaryGroupMassFormula_UJClassFin_den

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L

theorem UpperTheory.Kd.L.nrm :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [CharZero Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε) (l : ℕ) [Fact l.Prime] (A : ValuationSubring Ω), ((l : ℕ) : Ω) ∈ A.nonunits → ∀ (n M : ℕ), 0 < M → ∀ (w : X.K) (φ φ' : HahnSeries ℚ Ω), w ∈ KT X M → IsDl X A l n (M : ℚ) w φ → (∀ r : ℚ, φ.coeff r ≠ 0 → (r * M).den = 1) → (∀ r : ℚ, φ'.coeff r = if r.den = 1 then φ.coeff r else 0) → IsDl X A l n 1 (nrmT X M w) φ' := by sorry
