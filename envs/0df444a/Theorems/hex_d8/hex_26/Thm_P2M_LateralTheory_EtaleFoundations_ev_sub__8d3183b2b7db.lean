-- Prove2me | Theorems.hex_d8.hex_26.Thm_P2M_LateralTheory_EtaleFoundations_ev_sub__8d3183b2b7db
-- name    : P2M_LateralTheory_EtaleFoundations_ev_sub__8d3183b2b7db
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:38:50.550603+00:00
-- url     : https://prove2.me/theorems/d826db52-29b1-582e-aaf8-7646eba86fd1
-- title:
--   P2 M Lateral Theory Etale Foundations ev sub  8d3183b2b7db: P2 M Lateral Theory Etale Foundations ev sub  8d3183b2b7db
-- statement:
--   The P2 M Lateral Theory Etale Foundations ev sub  8d3183b2b7db construction uses the P2 M Lateral Theory Etale Foundations ev sub  8d3183b2b7db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipHomotopyPf.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipHomotopyPf.lean#L21-L24

import Definitions.hex_28.hex_e3.Def_Development_EtaleCohomology_TateTwists_CupflipAwFlipPf
import Definitions.hex_4d.hex_af.Def_Development_EtaleCohomology_TateTwists_CupflipHomotopyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations

theorem P2M_LateralTheory_EtaleFoundations_ev_sub__8d3183b2b7db {R : Type} [CommRing R] {E : Spc} {I : Cx R} {n : ℤ} (α β : Cochain ((chains R).obj E) I n) p s h U x :
    ev (α - β) p s h U x = ev α p s h U x - ev β p s h U x := by sorry

alias «LateralTheory».«EtaleFoundations».«ev_sub'» := P2M_LateralTheory_EtaleFoundations_ev_sub__8d3183b2b7db
