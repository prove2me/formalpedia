-- Prove2me | Theorems.hex_c3.hex_02.Thm_Formalism_MainNotions_TestSideCounting_pmat_map
-- name    : Formalism.MainNotions.TestSideCounting.pmat_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:49:53.436208+00:00
-- url     : https://prove2.me/theorems/c30216f8-bd36-5d47-92b4-c649deb05d5f
-- title:
--   Test Side Counting: pmat map
-- statement:
--   The Test Side Counting construction uses the pmat map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstDtop.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/SubstDtop.lean#L13-L17

import Definitions.hex_df.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DvdOfCompl
import Definitions.hex_0e.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_SubstDtop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.G.WittFrameLocaliserOrders MvPolynomial

theorem Formalism.MainNotions.TestSideCounting.pmat_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {n' r k : ℕ} (hrk : r ≤ k)
    (A : Fin r → Fin n') (P : Fin r → ℕ) : map f (pmat R hrk A P).det = (pmat R' hrk A P).det := by sorry
