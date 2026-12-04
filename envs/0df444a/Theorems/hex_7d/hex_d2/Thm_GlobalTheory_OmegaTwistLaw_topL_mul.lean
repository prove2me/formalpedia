-- Prove2me | Theorems.hex_7d.hex_d2.Thm_GlobalTheory_OmegaTwistLaw_topL_mul
-- name    : GlobalTheory.OmegaTwistLaw.topL_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T04:46:53.93148+00:00
-- url     : https://prove2.me/theorems/7dd211a1-73ff-5ff8-8a96-26cfb93bb027
-- title:
--   Omega Twist Law: top L mul
-- statement:
--   The Omega Twist Law construction uses the top L mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistPlacesLocalDatumBlockTriangularLaw.lean#L31-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistPlacesLocalDatumBlockTriangularLaw.lean#L31-L41

import Mathlib
import Definitions.hex_41.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameOnOne
import Definitions.hex_f9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistPlacesLocalDatumBlockTriangularLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.StepLaw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.OmegaTwistLaw
variable {κ : Type} [CommRing κ]

theorem GlobalTheory.OmegaTwistLaw.topL_mul {a b c r : ℕ} (ha : r ≤ a) (hb : r ≤ b) (hc : r ≤ c) (A : Matrix (Fin b) (Fin c) κ)
    {B : Matrix (Fin c) (Fin a) κ} (hB : LowZero r B) : topL r (A * B) = topL r A * topL r B := by sorry
