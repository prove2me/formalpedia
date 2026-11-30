-- Prove2me | Theorems.hex_b5.hex_68.Thm_GlobalTheory_UPel_HT_Datum_smul_VF
-- name    : GlobalTheory.UPel.HT.Datum.smul_VF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T23:03:36.075292+00:00
-- url     : https://prove2.me/theorems/b5685988-4d4a-50be-bdf3-109a21c9c1ef
-- title:
--   Datum: smul VF
-- statement:
--   The Datum construction uses the smul VF property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplittingFw.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSplittingFw.lean#L22-L23

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
import Definitions.hex_7c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplittingFw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)

theorem GlobalTheory.UPel.HT.Datum.smul_VF (x : D.F) (v : D.VF) :
    x • v = (((D.actF x : D.endO) : Module.End ℚ D.VQ) (v : D.VQ) : D.VF) := by sorry
