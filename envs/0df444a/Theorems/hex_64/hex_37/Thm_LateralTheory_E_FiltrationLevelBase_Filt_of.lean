-- Prove2me | Theorems.hex_64.hex_37.Thm_LateralTheory_E_FiltrationLevelBase_Filt_of
-- name    : LateralTheory.E.FiltrationLevelBase.Filt_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:45:34.885585+00:00
-- url     : https://prove2.me/theorems/6437bc8f-985a-5ed7-af7c-c5ee38963980
-- title:
--   Filtration Level Base: Filt of
-- statement:
--   The Filtration Level Base construction uses the Filt of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltrationLevelBase.lean#L18-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FiltrationLevelBase.lean#L18-L81

import Definitions.hex_93.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanCokernel
import Definitions.hex_a8.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanRelations
import Definitions.hex_4d.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelBase
import Theorems.hex_e1.hex_cd.Thm_LateralTheory_E_CechFiltPf_Filt_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
  LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.FiltrationLevelBase

theorem LateralTheory.E.FiltrationLevelBase.Filt_of (h0 : Step0) : LateralTheory.E.FiltrationLevelInjectivity.Filt := by sorry
