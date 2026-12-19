-- Prove2me | Theorems.hex_89.hex_01.Thm_GlobalTheory_Ord2_SelPerp_matQ_det_sq
-- name    : GlobalTheory.Ord2.SelPerp.matQ_det_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T15:11:06.229547+00:00
-- url     : https://prove2.me/theorems/89010f5b-ffe2-51f7-99a9-b11b78da7e6c
-- title:
--   Sel Perp: mat Q det sq
-- statement:
--   The Sel Perp construction uses the mat Q det sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlanePairingEquivariantTwistCartierDual.lean#L34-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlanePairingEquivariantTwistCartierDual.lean#L34-L43

import Mathlib
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DvdOfMemIk
import Definitions.hex_3d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlanePairingEquivariantTwistCartierDual
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s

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
variable {l : ℕ} [Fact l.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω]

theorem GlobalTheory.Ord2.SelPerp.matQ_det_sq (c : Coef l) (n : ℕ) (W : R2 Ω l) (hint : ∀ s i j, mat W s i j ∈ c.O)
    (hdet : dt W ^ 2 = 1) (s : G ℚ Ω) :
    (matQ c n W hint s 0 0 * matQ c n W hint s 1 1 - matQ c n W hint s 0 1 * matQ c n W hint s 1 0) ^ 2 = 1 := by sorry
