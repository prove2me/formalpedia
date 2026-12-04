-- Prove2me | Theorems.hex_ca.hex_7e.Thm_UpperTheory_V_InvT_invT_mem_KLev
-- name    : UpperTheory.V.InvT.invT_mem_KLev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:08:42.431416+00:00
-- url     : https://prove2.me/theorems/ca7eeb3c-23ef-55c2-a29c-d23dfae1e88c
-- title:
--   Inv T: inv T mem KLev
-- statement:
--   The Inv T construction uses the inv T mem KLev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L241-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RInv2.lean#L241-L246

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

theorem UpperTheory.V.InvT.invT_mem_KLev {M : ℕ} {k : GL (Fin a) (Af E)} (hk : k ∈ Af.KLev E a M) : invT a (Af E) k ∈ Af.KLev E a M := by sorry
