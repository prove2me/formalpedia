-- Prove2me | Theorems.hex_69.hex_50.Thm_Formalism_ExponentWindows_E_XDivisibilityOfActions_semilinearMatrixLattice_regular
-- name    : Formalism.ExponentWindows.E.XDivisibilityOfActions.semilinearMatrixLattice_regular
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:34:25.955844+00:00
-- url     : https://prove2.me/theorems/69502a3a-09bb-5ee7-9705-9d31243c15d2
-- title:
--   XDivisibility Of Actions: semilinear Matrix Lattice regular
-- statement:
--   The XDivisibility Of Actions construction uses the semilinear Matrix Lattice regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L728-L739
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L728-L739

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

theorem Formalism.ExponentWindows.E.XDivisibilityOfActions.semilinearMatrixLattice_regular (hX : X ∣ B.γ X) (n : ℕ) {r : ℕ} {Gi Q : Matrix (Fin r) (Fin r) (PowerSeries O)}
    (hGi : Gi = 1 - (X : PowerSeries O) • Q) : (semilinearMatrixLattice B n Gi).P9 := by sorry
