-- Prove2me | Theorems.hex_bc.hex_36.Thm_LateralTheory_E_GeoProof_affNbhd
-- name    : LateralTheory.E.GeoProof.affNbhd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:04:26.414346+00:00
-- url     : https://prove2.me/theorems/bc365bbd-6ecc-53c9-afb8-2ee61ccad36c
-- title:
--   Geo Proof: aff Nbhd
-- statement:
--   The Geo Proof construction uses the aff Nbhd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GeoProof.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GeoProof.lean#L9-L14

import Definitions.hex_c3.hex_01.Def_Development_EtaleCohomology_EtaleSheaves_BridgeYfiPf
import Definitions.hex_7a.hex_1e.Def_Development_EtaleCohomology_EtaleSheaves_GeoProof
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
open LateralTheory LateralTheory.E LateralTheory.E.GeoProof
open LateralTheory.E.E4 LateralTheory.E.Bridge_yfiPf

theorem LateralTheory.E.GeoProof.affNbhd {B : Scheme.{0}} (U : B.Etale) (u : U.left) :
    ∃ (U' : B.Etale) (a : U' ⟶ U) (R : CommRingCat.{0}) (_ : U'.left ≅ Spec R) (u' : U'.left), a.left u' = u := by sorry
