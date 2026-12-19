-- Prove2me | Theorems.hex_c8.hex_31.Thm_GlobalTheory_Ord2_SelPerp_exists_eq_tbA_mul
-- name    : GlobalTheory.Ord2.SelPerp.exists_eq_tbA_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T15:13:02.734607+00:00
-- url     : https://prove2.me/theorems/c83129aa-178b-59ec-95fe-d3825d833a4c
-- title:
--   Sel Perp: exists eq tb A mul
-- statement:
--   The Sel Perp construction uses the exists eq tb A mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqOrdDualGeneratorPairingOfAdditiveMap.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqOrdDualGeneratorPairingOfAdditiveMap.lean#L23-L44

import Mathlib
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DvdOfMemIk
import Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqOrdDualGeneratorPairingOfAdditiveMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.SelPerp

theorem GlobalTheory.Ord2.SelPerp.exists_eq_tbA_mul (l : ℕ) [Fact l.Prime] (c : Coef l) (n : ℕ) (φ : Qn c n →+ ZMod (l ^ n)) :
    ∃ b : Qn c n, ∀ a : Qn c n, φ a = GlobalTheory.Ord2.SelPerp.tbA c n (a * b) := by sorry
