-- Prove2me | Theorems.hex_b3.hex_d5.Thm_LateralTheory_E_EtaleNeighbourhoodSystem_cof
-- name    : LateralTheory.E.EtaleNeighbourhoodSystem.cof
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:07:14.464467+00:00
-- url     : https://prove2.me/theorems/b3d5a6b2-c034-598c-b891-294b40c6f1e0
-- title:
--   Etale Neighbourhood System: cof
-- statement:
--   The Etale Neighbourhood System construction uses the cof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHNbSysOf.lean#L56-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSHNbSysOf.lean#L56-L70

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
variable (Q : Set (Fb s).Elements) [Small.{0} Q]

theorem LateralTheory.E.EtaleNeighbourhoodSystem.cof (hwi : ∀ i, ∃ j ∈ Q, Nonempty (j ⟶ i)) : IsCofiltered (Jc s Q) := by sorry
