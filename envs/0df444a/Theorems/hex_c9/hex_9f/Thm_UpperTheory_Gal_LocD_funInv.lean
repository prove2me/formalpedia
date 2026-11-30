-- Prove2me | Theorems.hex_c9.hex_9f.Thm_UpperTheory_Gal_LocD_funInv
-- name    : UpperTheory.Gal.LocD.funInv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T17:48:22.72677+00:00
-- url     : https://prove2.me/theorems/c99f6b80-c0fd-508e-9dc2-1e54b4a8ffce
-- title:
--   Loc D: fun Inv
-- statement:
--   The Loc D construction uses the fun Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalDoubleCosets/FunInv.lean#L35-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalDoubleCosets/FunInv.lean#L35-L93

import Mathlib
import Definitions.hex_21.hex_ba.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_TracePow
import Definitions.hex_52.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_FunInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open UpperTheory UpperTheory.Gal UpperTheory.Gal.LocD

theorem UpperTheory.Gal.LocD.funInv (hBi : BiInv) (hMem : PrMem) (hLeft : PrLeft) (hAuto : PrAuto) (hSurj : PrSurj) (hEta : EtaEx) :
    FunInv := by sorry
