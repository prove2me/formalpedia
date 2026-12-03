-- Prove2me | Theorems.hex_ba.hex_cd.Thm_GlobalTheory_T_origin_ideal_extension_prime
-- name    : GlobalTheory.T.origin_ideal_extension_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T23:45:56.706159+00:00
-- url     : https://prove2.me/theorems/bacd6727-37bd-54a3-973d-1ee89fae509e
-- title:
--   T: origin ideal extension prime
-- statement:
--   The T construction uses the origin ideal extension prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OriginIdealExtensionPrime.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OriginIdealExtensionPrime.lean#L8-L13

import Mathlib
import Definitions.hex_93.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfOrdersOfZmodPExtremes
import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_e8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdealExtensionPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.origin_ideal_extension_prime : ∀ (A' : Type) [CommRing A'] [HenselianLocalRing A'] [IsSepClosed (ResidueField A')]
    (𝔭 : Ideal A') [𝔭.IsPrime] (E : Type) [CommRing E] [Algebra (Polynomial A') E]
    [Algebra.Etale (Polynomial A') E] (Q : Ideal E) [Q.IsPrime],
    Q.comap (algebraMap (Polynomial A') E) = GlobalTheory.KeyOriginCut.originIdeal A' →
    (𝔭.map ((algebraMap (Polynomial A') (Localization.AtPrime Q)).comp Polynomial.C)).IsPrime := by sorry
