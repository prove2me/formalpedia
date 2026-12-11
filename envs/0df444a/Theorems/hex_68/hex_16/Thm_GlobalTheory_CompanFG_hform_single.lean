-- Prove2me | Theorems.hex_68.hex_16.Thm_GlobalTheory_CompanFG_hform_single
-- name    : GlobalTheory.CompanFG.hform_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:40:56.709231+00:00
-- url     : https://prove2.me/theorems/6816f286-d9bc-50cd-8f46-bbd7904257a4
-- title:
--   Compan FG: hform single
-- statement:
--   The Compan FG construction uses the hform single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompanionHermitianLatticeFg.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CompanionHermitianLatticeFg.lean#L27-L30

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ba.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsRest
import Definitions.hex_d9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompanionHermitianLatticeFg
import Theorems.hex_d3.hex_1d.Thm_Formalism_DivisionValues_RationalHermitianForm_hform_single
import Theorems.hex_28.hex_28.Thm_Formalism_UG_P_hform_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU GlobalTheory.TwV
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanFG

theorem GlobalTheory.CompanFG.hform_single {E : Type} [Field E] {N : ℕ} (σ : E →+* E) (J : Matrix (Fin N) (Fin N) E)
    (c : E) (i : Fin N) (y : Fin N → E) :
    hform σ J (c • Pi.single i 1) y = σ c * (J *ᵥ y) i := by sorry
