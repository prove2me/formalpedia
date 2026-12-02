-- Prove2me | Theorems.hex_58.hex_c1.Thm_LateralTheory_E_TruncationCokernelLevelRelations_TruncCok_of
-- name    : LateralTheory.E.TruncationCokernelLevelRelations.TruncCok_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T17:14:13.253981+00:00
-- url     : https://prove2.me/theorems/58c1196f-0150-5ae8-be2e-c1c1869dfec4
-- title:
--   Truncation Cokernel Level Relations: Trunc Cok of
-- statement:
--   The Truncation Cokernel Level Relations construction uses the Trunc Cok of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ArchimedeanCokernel.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ArchimedeanCokernel.lean#L8-L14

import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
import Definitions.hex_9b.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent_DescLocOf
import Definitions.hex_aa.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_FiltrationLevelInjectivity
import Definitions.hex_61.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelIsomorphism
import Definitions.hex_93.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanCokernel
import Theorems.hex_92.hex_ff.Thm_LateralTheory_E_TruncCokPf_TruncCok_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.LeafGhostCut

theorem LateralTheory.E.TruncationCokernelLevelRelations.TruncCok_of (hD : LateralTheory.E.TruncationKernel.RelDesc) : LateralTheory.E.DescLocPf.Fine.TruncCok := by sorry
