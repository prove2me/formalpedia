-- Prove2me | Theorems.hex_7e.hex_71.Thm_P2M_LateralTheory_E_TruncBijPf___preC_bd5a251492c2
-- name    : P2M_LateralTheory_E_TruncBijPf___preC_bd5a251492c2
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T16:03:36.423168+00:00
-- url     : https://prove2.me/theorems/7e712b20-5c9e-53c3-80ea-1af25775b985
-- title:
--   P2 M Lateral Theory E Trunc Bij Pf   pre C bd5a251492c2: P2 M Lateral Theory E Trunc Bij Pf   pre C bd5a251492c2
-- statement:
--   The P2 M Lateral Theory E Trunc Bij Pf   pre C bd5a251492c2 construction uses the P2 M Lateral Theory E Trunc Bij Pf   pre C bd5a251492c2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncBijPf.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncBijPf.lean#L19-L20

import Definitions.hex_b8.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_TruncPf
import Definitions.hex_a9.hex_cf.Def_Development_EtaleCohomology_EtaleSheaves_TruncBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.TruncBijPf
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] {K K' L : CochainComplex C ℤ}

theorem P2M_LateralTheory_E_TruncBijPf___preC_bd5a251492c2 (g : K ⟶ K') {j : ℤ} (z : Cochain K' L j) (k : ℤ) : δ j k (preC g z) = preC g (δ j k z) := by sorry

alias «LateralTheory».«E».«TruncBijPf».«δ_preC» := P2M_LateralTheory_E_TruncBijPf___preC_bd5a251492c2
