-- Prove2me | Theorems.hex_d1.hex_d2.Thm_LateralTheory_E_LeafKumSpecPf_freeGen_res
-- name    : LateralTheory.E.LeafKumSpecPf.freeGen_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:58:31.407865+00:00
-- url     : https://prove2.me/theorems/d1d2224e-a7ee-5527-80ab-0e99a97ae83f
-- title:
--   Leaf Kum Spec Pf: free Gen res
-- statement:
--   The Leaf Kum Spec Pf construction uses the free Gen res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKumSpecPfEv.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKumSpecPfEv.lean#L8-L18

import Definitions.hex_ed.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPf
import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafKumSpecPf

theorem LateralTheory.E.LeafKumSpecPf.freeGen_res (R : Type) [CommRing R] (P : PSh) {V U : Scheme.{0}} (g : V ⟶ U) (x : P.obj (op U)) :
    Sec.res g (freeGen R P U x) = freeGen R P V (P.map g.op x) := by sorry
