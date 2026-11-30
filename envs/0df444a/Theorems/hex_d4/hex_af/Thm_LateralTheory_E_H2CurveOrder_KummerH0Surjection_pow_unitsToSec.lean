-- Prove2me | Theorems.hex_d4.hex_af.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_pow_unitsToSec
-- name    : LateralTheory.E.H2CurveOrder.KummerH0Surjection.pow_unitsToSec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:35:44.381341+00:00
-- url     : https://prove2.me/theorems/d4af41dc-1621-5c05-b53b-0d1e64e0afbb
-- title:
--   Kummer H0 Surjection: pow units To Sec
-- statement:
--   The Kummer H0 Surjection construction uses the pow units To Sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/KummerH0Surjection.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/KummerH0Surjection.lean#L69-L73

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.KummerH0Surjection

theorem LateralTheory.E.H2CurveOrder.KummerH0Surjection.pow_unitsToSec (q : ℕ) (U : Scheme.{0}) (x : Additive (Γ(U, ⊤))ˣ) :
    Sec.map (powGm q) (unitsToSec U x) = unitsToSec U (q • x) := by sorry
