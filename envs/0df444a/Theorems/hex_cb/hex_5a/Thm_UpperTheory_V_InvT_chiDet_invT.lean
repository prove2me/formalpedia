-- Prove2me | Theorems.hex_cb.hex_5a.Thm_UpperTheory_V_InvT_chiDet_invT
-- name    : UpperTheory.V.InvT.chiDet_invT
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:54:16.819338+00:00
-- url     : https://prove2.me/theorems/cb5a03d9-871e-58f9-b52b-6fdfe286a60e
-- title:
--   Inv T: chi Det inv T
-- statement:
--   The Inv T construction uses the chi Det inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L178-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L178-L179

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

theorem UpperTheory.V.InvT.chiDet_invT (χ : Formalism.L2.Host.HChar E) (g : GA E a) : chiDet a χ (invT a (Ad E) g) = chiDet a χ⁻¹ g := by sorry
