-- Prove2me | Theorems.hex_91.hex_73.Thm_UpperTheory_V_InvT_finGL_invT
-- name    : UpperTheory.V.InvT.finGL_invT
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:01:06.244831+00:00
-- url     : https://prove2.me/theorems/9173e19c-0b4f-5d05-b203-d231ccf573bb
-- title:
--   Inv T: fin GL inv T
-- statement:
--   The Inv T construction uses the fin GL inv T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L172-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L172-L173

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

theorem UpperTheory.V.InvT.finGL_invT (k : GL (Fin a) (Af E)) : finGL E a (invT a (Af E) k) = invT a (Ad E) (finGL E a k) := by sorry
