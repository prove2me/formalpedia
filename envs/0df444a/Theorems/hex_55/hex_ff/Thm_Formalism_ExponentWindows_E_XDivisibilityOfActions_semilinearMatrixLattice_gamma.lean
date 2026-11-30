-- Prove2me | Theorems.hex_55.hex_ff.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_semilinearMatrixLattice_gamma
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.semilinearMatrixLattice_gamma
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:33:46.111463+00:00
-- url     : https://prove2.me/theorems/55ffa65e-1164-5733-9b0b-cac610c807a2
-- title:
--   XDivisibility Of Actions: semilinear Matrix Lattice gamma
-- statement:
--   The XDivisibility Of Actions construction uses the semilinear Matrix Lattice gamma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L725-L726
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L725-L726

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.semilinearMatrixLattice_gamma (n : ℕ) {r : ℕ} (Gi : Matrix (Fin r) (Fin r) (PowerSeries O)) (i : ZMod n)
    (y : Fin r → PowerSeries O) : (semilinearMatrixLattice B n Gi).γ i y = Gi.mulVec fun m => B.γ (y m) := by sorry
