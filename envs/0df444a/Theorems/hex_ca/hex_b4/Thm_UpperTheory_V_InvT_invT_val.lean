-- Prove2me | Theorems.hex_ca.hex_b4.Thm_UpperTheory_V_InvT_invT_val
-- name    : UpperTheory.V.InvT.invT_val
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:49:04.105483+00:00
-- url     : https://prove2.me/theorems/cab42c3b-8f3e-5176-8284-6a377fce9f2b
-- title:
--   Inv T: inv T val
-- statement:
--   The Inv T construction uses the inv T val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L15-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L15-L15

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
variable {R S : Type} [CommRing R] [CommRing S] {a : ℕ}

theorem UpperTheory.V.InvT.invT_val (g : GL (Fin a) R) : (invT a R g).val = (g⁻¹).valᵀ := by sorry
