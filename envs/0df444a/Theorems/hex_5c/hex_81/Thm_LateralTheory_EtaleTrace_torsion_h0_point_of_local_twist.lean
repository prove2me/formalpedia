-- Prove2me | Theorems.hex_5c.hex_81.Thm_LateralTheory_EtaleTrace_torsion_h0_point_of_local_twist
-- name    : LateralTheory.EtaleTrace.torsion_h0_point_of_local_twist
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:40:22.316912+00:00
-- url     : https://prove2.me/theorems/5c810db1-f4ae-55c2-9287-c8c6a0884ab9
-- title:
--   Etale Trace: torsion h0 point of local twist
-- statement:
--   The Etale Trace construction uses the torsion h0 point of local twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TorsionH0PointOfLocalTwist.lean#L32-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/TorsionH0PointOfLocalTwist.lean#L32-L75

import Definitions.hex_a6.hex_f4.Def_Development_EtaleCohomology_EtaleTrace_EtaleTateTwistSectionsDeterminedByPointsOfProper
import Definitions.hex_cd.hex_50.Def_Development_EtaleCohomology_TateTwists_StrictHenselianAcyclic
import Definitions.hex_63.hex_77.Def_Development_EtaleCohomology_EtaleTrace_TorsionH0PointOfLocalTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.EtaleTrace

theorem LateralTheory.EtaleTrace.torsion_h0_point_of_local_twist (hTw : LateralTheory.EtaleFoundations.CongruenceLocalDecomposition.TwLoc) (hC : PtCover) (hZ : TwZero) (hE : EvNat) (hQ : CocEq) : TorsionH0PointGenerated := by sorry
