-- Prove2me | Theorems.hex_d5.hex_bc.Thm_P2M_GlobalTheory_HodgeCoh_to__omSecEquiv_e5549a506219
-- name    : P2M_GlobalTheory_HodgeCoh_to__omSecEquiv_e5549a506219
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:49:14.076149+00:00
-- url     : https://prove2.me/theorems/d5bc6bed-adce-5d05-82da-cc717646bc05
-- title:
--   P2 M Global Theory Hodge Coh to  om Sec Equiv e5549a506219: P2 M Global Theory Hodge Coh to  om Sec Equiv e5549a506219
-- statement:
--   The P2 M Global Theory Hodge Coh to  om Sec Equiv e5549a506219 construction uses the P2 M Global Theory Hodge Coh to  om Sec Equiv e5549a506219 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapSecEq.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapSecEq.lean#L46-L48

import Mathlib
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ToPtIdPtBijective
import Definitions.hex_7d.hex_93.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SurjectiveOfLocallySurjective
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_34.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgebraMapSecEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
variable {k : Type} [CommRing k] {X X' : Scheme.{0}}

theorem P2M_GlobalTheory_HodgeCoh_to__omSecEquiv_e5549a506219 (s : X ⟶ Sp k) (q : ℕ) (U : X.affineOpens) (x : OmU s U.1 q) :
    letI := algΓ s
    sectionsOn.toΓ (Omega s q) U.1 (omSecEquiv s q U x) = toOm s q U.1 x := by sorry

alias «GlobalTheory».«HodgeCoh».«toΓ_omSecEquiv» := P2M_GlobalTheory_HodgeCoh_to__omSecEquiv_e5549a506219
