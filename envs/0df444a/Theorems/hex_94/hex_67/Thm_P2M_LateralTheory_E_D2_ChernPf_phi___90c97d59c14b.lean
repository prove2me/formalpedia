-- Prove2me | Theorems.hex_94.hex_67.Thm_P2M_LateralTheory_E_D2_ChernPf_phi___90c97d59c14b
-- name    : P2M_LateralTheory_E_D2_ChernPf_phi___90c97d59c14b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:25.669012+00:00
-- url     : https://prove2.me/theorems/94679a68-edee-4c1f-9a1c-3942725c0fdf
-- title:
--   P2 M Lateral Theory E D2 Chern Pf phi   90c97d59c14b: P2 M Lateral Theory E D2 Chern Pf phi   90c97d59c14b
-- statement:
--   The P2 M Lateral Theory E D2 Chern Pf phi   90c97d59c14b construction uses the P2 M Lateral Theory E D2 Chern Pf phi   90c97d59c14b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChernPf.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafChernPf.lean#L33-L42

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_1c.hex_ad.Def_Development_EtaleCohomology_EtaleSheaves_LeafChernPf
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
open LateralTheory LateralTheory.E LateralTheory.E.D2 LateralTheory.E.D2.ChernPf
variable {q : ℕ} {E : Spc} {N : ℕ}

theorem P2M_LateralTheory_E_D2_ChernPf_phi___90c97d59c14b (P : Collected q) (h : Inv q E) (V : E ⟶ ofCat (glCat N))
    (a : ∀ j : Fin N, Ht q E (2 * (N : ℤ) - 2 * ((j : ℕ) : ℤ)) ((N : ℤ) - ((j : ℕ) : ℤ))) :
    P.ι (inv_of (PB.pr V) h) N (Phi V a) = ∑ j : Fin N, P.map (PB.pr V) (inv_of (PB.pr V) h) h
      (P.ι h (N - j) ((a j).cast (by have := j.isLt; omega) (by have := j.isLt; omega))) *
      P.deg1 (inv_of (PB.pr V) h) (c1 q (PB.line V)) ^ (j : ℕ) := by sorry

alias «LateralTheory».«E».«D2».«ChernPf».«phi_ι» := P2M_LateralTheory_E_D2_ChernPf_phi___90c97d59c14b
