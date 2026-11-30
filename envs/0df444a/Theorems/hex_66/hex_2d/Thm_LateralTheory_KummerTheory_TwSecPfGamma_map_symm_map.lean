-- Prove2me | Theorems.hex_66.hex_2d.Thm_LateralTheory_KummerTheory_TwSecPfGamma_map_symm_map
-- name    : LateralTheory.KummerTheory.TwSecPfGamma.map_symm_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:22:45.242109+00:00
-- url     : https://prove2.me/theorems/662dfe53-5728-518c-bde1-d7916b0a4fe1
-- title:
--   Tw Sec Pf Gamma: map symm map
-- statement:
--   The Tw Sec Pf Gamma construction uses the map symm map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSecPfGamma.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSecPfGamma.lean#L8-L13

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_48.hex_de.Def_Development_EtaleCohomology_KummerTheory_TwSecPfGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwSecPfGamma

theorem LateralTheory.KummerTheory.TwSecPfGamma.map_symm_map {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) (f : B[X]) :
    (f.map (e.symm : B →+* A)).map (e : A →+* B) = f := by sorry
