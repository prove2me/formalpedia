-- Prove2me | Theorems.hex_80.hex_de.Thm_LateralTheory_E_FiltGenPf_smul_fromSingleMk
-- name    : LateralTheory.E.FiltGenPf.smul_fromSingleMk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:00:21.19733+00:00
-- url     : https://prove2.me/theorems/80deb28e-0b8b-54a3-a98c-c88dc5090b6b
-- title:
--   Filt Gen Pf: smul from Single Mk
-- statement:
--   The Filt Gen Pf construction uses the smul from Single Mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltGenPf.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltGenPf.lean#L26-L29

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_5f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_FiltGenPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.FiltGenPf
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem LateralTheory.E.FiltGenPf.smul_fromSingleMk {X : C} {I : CochainComplex C ℤ} (k : ℤ) (ε : ℤˣ) {q m : ℤ}
    (g : X ⟶ I.X q) (hq : k + m = q) :
    ε • Cochain.fromSingleMk (p := k) g hq = Cochain.fromSingleMk (p := k) (ε • g) hq := by sorry
