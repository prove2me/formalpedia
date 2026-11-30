-- Prove2me | Theorems.hex_5f.hex_68.Thm_GlobalTheory_CentTorus_mem_simR
-- name    : GlobalTheory.CentTorus.mem_simR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:06:20.592561+00:00
-- url     : https://prove2.me/theorems/5f68962e-8fbc-504c-9221-8a4201ebd402
-- title:
--   Cent Torus: mem sim R
-- statement:
--   The Cent Torus construction uses the mem sim R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSimR.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemSimR.lean#L32-L33

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_65.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSimR
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.LKTrip GlobalTheory.LKMid
open scoped TensorProduct
open GlobalTheory GlobalTheory.CentTorus

theorem GlobalTheory.CentTorus.mem_simR {R : Type} [CommRing R] {A : Type} [CommRing A] [Algebra R A] {c : A →ₐ[R] A} {x : Aˣ} :
    x ∈ simR R c ↔ ∃ t : Rˣ, (x : A) * c x = algebraMap R A t := by sorry
