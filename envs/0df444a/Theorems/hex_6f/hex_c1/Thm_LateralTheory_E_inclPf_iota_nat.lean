-- Prove2me | Theorems.hex_6f.hex_c1.Thm_LateralTheory_E_inclPf_iota_nat
-- name    : LateralTheory.E.inclPf.iota_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:32:29.848139+00:00
-- url     : https://prove2.me/theorems/6fc1803b-f684-4fb4-8efc-d35da6ab1cd1
-- title:
--   incl Pf: iota nat
-- statement:
--   The incl Pf construction uses the iota nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/inclPf.lean#L58-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/inclPf.lean#L58-L67

import Definitions.hex_a5.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_stupidPf
import Definitions.hex_44.hex_e5.Def_Development_EtaleCohomology_EtaleSheaves_inclPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC CochainComplex.HomComplex LateralTheory.E.CxDescPf
open LateralTheory LateralTheory.E LateralTheory.E.inclPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] (K : CochainComplex C ℤ) (M : ℤ)

theorem LateralTheory.E.inclPf.iota_nat {K L : CochainComplex C ℤ} (g : K ⟶ L) :
    HomologicalComplex.stupidTruncMap g (E M) ≫ iota L M = iota K M ≫ g := by sorry
