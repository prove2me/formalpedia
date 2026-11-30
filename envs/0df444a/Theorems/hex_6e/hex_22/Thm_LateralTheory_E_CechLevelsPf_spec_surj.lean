-- Prove2me | Theorems.hex_6e.hex_22.Thm_LateralTheory_E_CechLevelsPf_spec_surj
-- name    : LateralTheory.E.CechLevelsPf.spec_surj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:53:31.529763+00:00
-- url     : https://prove2.me/theorems/6e22644d-22de-42bc-8391-d88c1ff008a8
-- title:
--   Cech Levels Pf: spec surj
-- statement:
--   The Cech Levels Pf construction uses the spec surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevels.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevels.lean#L37-L39

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Definitions.hex_dc.hex_46.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels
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
open LateralTheory LateralTheory.E LateralTheory.E.CechLevelsPf
open PrimeSpectrum

theorem LateralTheory.E.CechLevelsPf.spec_surj {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hs : Function.Surjective (PrimeSpectrum.comap f)) : Surjective (Spec.map (CommRingCat.ofHom f)) := by sorry
