-- Prove2me | Theorems.hex_85.hex_f7.Thm_P2M_GlobalTheory_HodgeCoh_to__omSecIso_hom_1d4ec0559cb9
-- name    : P2M_GlobalTheory_HodgeCoh_to__omSecIso_hom_1d4ec0559cb9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:49:17.374251+00:00
-- url     : https://prove2.me/theorems/85f7ded0-5f54-5d79-8a55-31df4b126258
-- title:
--   P2 M Global Theory Hodge Coh to  om Sec Iso hom 1d4ec0559cb9: P2 M Global Theory Hodge Coh to  om Sec Iso hom 1d4ec0559cb9
-- statement:
--   The P2 M Global Theory Hodge Coh to  om Sec Iso hom 1d4ec0559cb9 construction uses the P2 M Global Theory Hodge Coh to  om Sec Iso hom 1d4ec0559cb9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapSecEq.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AlgebraMapSecEq.lean#L57-L59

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

theorem P2M_GlobalTheory_HodgeCoh_to__omSecIso_hom_1d4ec0559cb9 (s : X ⟶ Sp k) (q : ℕ) (U : AffOp X) (x : OmU s U.unop.1 q) :
    letI := algΓ s
    sectionsOn.toΓ (Omega s q) U.unop.1 (((omSecIso s q).hom.app U).hom x) = toOm s q U.unop.1 x := by sorry

alias «GlobalTheory».«HodgeCoh».«toΓ_omSecIso_hom» := P2M_GlobalTheory_HodgeCoh_to__omSecIso_hom_1d4ec0559cb9
