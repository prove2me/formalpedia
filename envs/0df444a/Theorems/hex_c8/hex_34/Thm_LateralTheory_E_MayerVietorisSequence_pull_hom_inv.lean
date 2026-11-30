-- Prove2me | Theorems.hex_c8.hex_34.Thm_LateralTheory_E_MayerVietorisSequence_pull_hom_inv
-- name    : LateralTheory.E.MayerVietorisSequence.pull_hom_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:10.113865+00:00
-- url     : https://prove2.me/theorems/c834bb59-63f8-51ad-bc1d-128a33e904fd
-- title:
--   Mayer Vietoris Sequence: pull hom inv
-- statement:
--   The Mayer Vietoris Sequence construction uses the pull hom inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MayerVietorisSequence.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MayerVietorisSequence.lean#L25-L27

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence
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
open LateralTheory LateralTheory.E LateralTheory.E.MayerVietorisSequence
variable (R : Type) [CommRing R]

theorem LateralTheory.E.MayerVietorisSequence.pull_hom_inv {E E' : Spc} (e : E ⟶ E') [IsIso e] (F : Shv R) (n : ℤ) (x : H R E F n) :
    pull R e F n (pull R (inv e) F n x) = x := by sorry
