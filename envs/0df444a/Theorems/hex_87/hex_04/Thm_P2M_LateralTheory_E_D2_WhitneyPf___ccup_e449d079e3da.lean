-- Prove2me | Theorems.hex_87.hex_04.Thm_P2M_LateralTheory_E_D2_WhitneyPf___ccup_e449d079e3da
-- name    : P2M_LateralTheory_E_D2_WhitneyPf___ccup_e449d079e3da
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:47:26.519166+00:00
-- url     : https://prove2.me/theorems/8704a13f-ae7e-58ed-bf33-f37faf3e4738
-- title:
--   P2 M Lateral Theory E D2 Whitney Pf   ccup e449d079e3da: P2 M Lateral Theory E D2 Whitney Pf   ccup e449d079e3da
-- statement:
--   The P2 M Lateral Theory E D2 Whitney Pf   ccup e449d079e3da construction uses the P2 M Lateral Theory E D2 Whitney Pf   ccup e449d079e3da property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafWhitneyPf.lean#L51-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafWhitneyPf.lean#L51-L53

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_8c.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafWhitneyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.WhitneyPf
variable {q : ℕ}

theorem P2M_LateralTheory_E_D2_WhitneyPf___ccup_e449d079e3da (P : Collected q) {E : Spc} (h : Inv q E) {i j k : ℕ} (a : Ht q E (2 * i) i) (b : Ht q E (2 * j) j)
    (hk : i + j = k) : P.ι h k (ccup a b hk) = P.ι h i a * P.ι h j b := by sorry

alias «LateralTheory».«E».«D2».«WhitneyPf».«ι_ccup» := P2M_LateralTheory_E_D2_WhitneyPf___ccup_e449d079e3da
