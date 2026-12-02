-- Prove2me | Theorems.hex_af.hex_7d.Thm_LateralTheory_EtaleFoundations_TwLocPf_ofRings_sec_res
-- name    : LateralTheory.EtaleFoundations.TwLocPf.ofRings_sec_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:39:42.039154+00:00
-- url     : https://prove2.me/theorems/af7de57a-b7d2-5500-91a5-ceda8b80fb7b
-- title:
--   Tw Loc Pf: of Rings sec res
-- statement:
--   The Tw Loc Pf construction uses the of Rings sec res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwLocPfR.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwLocPfR.lean#L8-L14

import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Definitions.hex_a4.hex_cc.Def_Development_EtaleCohomology_TateTwists_TwLocPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct GlobalTheory.EtC GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TwLocPf

theorem LateralTheory.EtaleFoundations.TwLocPf.ofRings_sec_res {R : Type} [CommRing R] (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R)) {V U : Scheme.{0}}
    (g : V ⟶ U) (x : M.obj Γ(U, ⊤)) :
    Sec.res g (ofRings.sec M U x) = ofRings.sec M V ((M.map g.appTop).hom x) := by sorry
