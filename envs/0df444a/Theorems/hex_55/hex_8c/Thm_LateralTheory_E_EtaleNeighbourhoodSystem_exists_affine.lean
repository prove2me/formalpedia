-- Prove2me | Theorems.hex_55.hex_8c.Thm_LateralTheory_E_EtaleNeighbourhoodSystem_exists_affine
-- name    : LateralTheory.E.EtaleNeighbourhoodSystem.exists_affine
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:06:58.139809+00:00
-- url     : https://prove2.me/theorems/558c1761-5357-51bf-ac63-576d67f798f4
-- title:
--   Etale Neighbourhood System: exists affine
-- statement:
--   The Etale Neighbourhood System construction uses the exists affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHNbSysOf.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHNbSysOf.lean#L14-L30

import Definitions.hex_fe.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHNbSys
import Definitions.hex_ff.hex_62.Def_Development_EtaleCohomology_EtaleSheaves_LeafSHNbSysOf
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
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafInj0Pf LateralTheory.E.LeafInj0VPf LateralTheory.E.LeafSHPtPf LateralTheory.E.StrictHenselianNeighbourhood
open LateralTheory LateralTheory.E LateralTheory.E.EtaleNeighbourhoodSystem
variable {S : Scheme.{0}} {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)

theorem LateralTheory.E.EtaleNeighbourhoodSystem.exists_affine (i : (Fb s).Elements) :
    ∃ j : (Fb s).Elements, IsAffine j.1.left ∧ Nonempty (j ⟶ i) := by sorry
