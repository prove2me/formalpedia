-- Prove2me | Theorems.hex_ab.hex_29.Thm_GlobalTheory_Ord2_SelPerp_coef_free_pairSurj
-- name    : GlobalTheory.Ord2.SelPerp.coef_free_pairSurj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T15:11:50.515984+00:00
-- url     : https://prove2.me/theorems/ab29cf1d-d516-5be2-a1dc-332501e730ff
-- title:
--   Sel Perp: coef free pair Surj
-- statement:
--   The Sel Perp construction uses the coef free pair Surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqOrdDualGeneratorPairingOfAdditiveMap.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqOrdDualGeneratorPairingOfAdditiveMap.lean#L8-L21

import Mathlib
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DvdOfMemIk
import Definitions.hex_28.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqOrdDualGeneratorPairingOfAdditiveMap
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

theorem GlobalTheory.Ord2.SelPerp.coef_free_pairSurj (l : ℕ) [Fact l.Prime] (c : Coef l) : Module.Free ℤ_[l] c.O := by sorry
