-- Prove2me | Theorems.hex_7d.hex_6a.Thm_LateralTheory_E_ChernCocycleEdgeCoboundary_etale_kummer_chern_cochain_coboundary_vanishes_on_edges_of_local_roots
-- name    : LateralTheory.E.ChernCocycleEdgeCoboundary.etale_kummer_chern_cochain_coboundary_vanishes_on_edges_of_local_roots
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:55:14.202372+00:00
-- url     : https://prove2.me/theorems/7d6a6b84-3f88-568d-8bab-01b3b5748528
-- title:
--   Chern Cocycle Edge Coboundary: etale kummer chern cochain coboundary vanishes on edges of local roots
-- statement:
--   The Chern Cocycle Edge Coboundary construction uses the etale kummer chern cochain coboundary vanishes on edges of local roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleFirst.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassCocycleFirst.lean#L17-L30

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_fe.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleFirst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleEdgeCoboundary

theorem LateralTheory.E.ChernCocycleEdgeCoboundary.etale_kummer_chern_cochain_coboundary_vanishes_on_edges_of_local_roots (hr : LateralTheory.E.ChernClassRootLocalization.LeafRootLoc) : LateralTheory.E.ChernClassExistence.EtaleKummerChernCochainCoboundaryVanishesOnEdges := by sorry
