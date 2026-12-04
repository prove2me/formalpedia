-- Prove2me | Theorems.hex_91.hex_0f.Thm_UpperTheory_V_Lit_Dr_ev_tmul
-- name    : UpperTheory.V.Lit.Dr.ev_tmul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:48:06.56739+00:00
-- url     : https://prove2.me/theorems/910f9c99-3370-578f-9a50-66d192ccb33e
-- title:
--   Dr: ev tmul
-- statement:
--   The Dr construction uses the ev tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/SandMemCone.lean#L77-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/SandMemCone.lean#L77-L77

import Definitions.hex_68.hex_c0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DeRham
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm
import Definitions.hex_43.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SandMemCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem UpperTheory.V.Lit.Dr.ev_tmul {d : ℕ} (φ : Sm E a) (v : Fin d → ℂ) (g : GA E a) : ev (φ ⊗ₜ[ℂ] v) g = φ.1 g • v := by sorry

attribute [defeq] UpperTheory.V.Lit.Dr.ev_tmul
