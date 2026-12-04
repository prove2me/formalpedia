-- Prove2me | Theorems.hex_7b.hex_71.Thm_UpperTheory_V_InvT_isCuspidal_invT
-- name    : UpperTheory.V.InvT.isCuspidal_invT
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:08:44.835482+00:00
-- url     : https://prove2.me/theorems/7b716d41-2c4f-5e5e-b311-d20ff7649d85
-- title:
--   Inv T: is Cuspidal inv T
-- statement:
--   The Inv T construction uses the is Cuspidal inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L181-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L181-L215

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.InvT
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem UpperTheory.V.InvT.isCuspidal_invT {φ : GA E a → ℂ} (hl : ∀ γ g, φ (ratGL E a γ * g) = φ g) (h : IsCuspidal φ) :
    IsCuspidal fun g => φ (invT a (Ad E) g) := by sorry
