-- Prove2me | Theorems.hex_c2.hex_02.Thm_P2M_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_k__k__53385c9f3c08
-- name    : P2M_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_k__k__53385c9f3c08
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:46:24.393651+00:00
-- url     : https://prove2.me/theorems/c2024e0e-cc4d-51ae-81de-83dd508678a9
-- title:
--   P2 M Lateral Theory E H2 Curve Order Leaf Unit Root Pf k  k  53385c9f3c08: P2 M Lateral Theory E H2 Curve Order Leaf Unit Root Pf k  k  53385c9f3c08
-- statement:
--   The P2 M Lateral Theory E H2 Curve Order Leaf Unit Root Pf k  k  53385c9f3c08 construction uses the P2 M Lateral Theory E H2 Curve Order Leaf Unit Root Pf k  k  53385c9f3c08 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafUnitRootPf.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafUnitRootPf.lean#L89-L97

import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafUnitRootPf
variable {R : Type} [CommRing R]
variable (q : ℕ) [NeZero q] (V : Scheme.{0}) (b : (Γ(V, ⊤))ˣ)

theorem P2M_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_k__k__53385c9f3c08 : kφ q V b ≫ kψ q V b = (kπ q V b).appTop := by sorry

alias «LateralTheory».«E».«H2CurveOrder».«LeafUnitRootPf».«kφ_kψ» := P2M_LateralTheory_E_H2CurveOrder_LeafUnitRootPf_k__k__53385c9f3c08
