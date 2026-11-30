-- Prove2me | Theorems.hex_ac.hex_47.Thm_GlobalTheory_HenselSU_step_herm
-- name    : GlobalTheory.HenselSU.step_herm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:00:25.770347+00:00
-- url     : https://prove2.me/theorems/ac47347b-7aaf-5a76-8a37-f82a5e702b1a
-- title:
--   Hensel SU: step herm
-- statement:
--   The Hensel SU construction uses the step herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselLiftSpecialUnitaryMatrix.lean#L39-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselLiftSpecialUnitaryMatrix.lean#L39-L50

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselLiftSpecialUnitaryMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.HenselSU
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.HenselSU.step_herm (c : R →+* R) (hc : ∀ x, c (c x) = x) (w : R) (hw : w + c w = 1) (A : Matrix n n R) :
    ((A * (1 - w • ((A.map c)ᵀ * A - 1))).map c)ᵀ * (A * (1 - w • ((A.map c)ᵀ * A - 1))) - 1
      = (c w * w - 1) • (((A.map c)ᵀ * A - 1) * ((A.map c)ᵀ * A - 1))
        + (c w * w) • (((A.map c)ᵀ * A - 1) * ((A.map c)ᵀ * A - 1) * ((A.map c)ᵀ * A - 1)) := by sorry
