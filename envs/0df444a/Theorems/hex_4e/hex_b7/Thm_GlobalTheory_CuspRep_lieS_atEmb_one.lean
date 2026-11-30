-- Prove2me | Theorems.hex_4e.hex_b7.Thm_GlobalTheory_CuspRep_lieS_atEmb_one
-- name    : GlobalTheory.CuspRep.lieS_atEmb_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:08:17.961526+00:00
-- url     : https://prove2.me/theorems/4eb7eedc-a51d-5913-9113-b021aa518ace
-- title:
--   Cusp Rep: lie S at Emb one
-- statement:
--   The Cusp Rep construction uses the lie S at Emb one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CommuteCapOfCommuteEop.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CommuteCapOfCommuteEop.lean#L30-L35

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_fb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CommuteCapOfCommuteEop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.CuspRep.lieS_atEmb_one (τ : E →+* ℂ) (i j : Fin a) :
    lieS E a i j (atEmb τ 1) = Eop τ i j + Eop (ComplexEmbedding.conjugate τ) i j := by sorry
