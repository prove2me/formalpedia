-- Prove2me | Theorems.hex_9b.hex_44.Thm_LateralTheory_E_HKCoprodPf_bij
-- name    : LateralTheory.E.HKCoprodPf.bij
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T09:42:06.867307+00:00
-- url     : https://prove2.me/theorems/9b44687c-b9ae-573e-8719-1b2766926612
-- title:
--   HKCoprod Pf: bij
-- statement:
--   The HKCoprod Pf construction uses the bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HKCoprodPf.lean#L46-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HKCoprodPf.lean#L46-L76

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_f3.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_HKCoprodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.HKCoprodPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type} {K : ι → CochainComplex C ℤ} (c : Cofan K)
  (hc : ∀ p, IsColimit ((HomologicalComplex.eval C (ComplexShape.up ℤ) p).mapCocone c)) {L : CochainComplex C ℤ}
include hc

theorem LateralTheory.E.HKCoprodPf.bij (n : ℤ) : Function.Bijective fun (x : CohomologyClass c.pt L n) (j : ι) =>
    cpre (Cocycle.ofHom (c.inj j)) L n n (zero_add n) x := by sorry
