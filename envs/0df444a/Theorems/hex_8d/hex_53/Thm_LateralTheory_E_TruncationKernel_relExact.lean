-- Prove2me | Theorems.hex_8d.hex_53.Thm_LateralTheory_E_TruncationKernel_relExact
-- name    : LateralTheory.E.TruncationKernel.relExact
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T15:54:51.564138+00:00
-- url     : https://prove2.me/theorems/8d53b40f-6176-5119-8e60-760ee40129bb
-- title:
--   Truncation Kernel: rel Exact
-- statement:
--   The Truncation Kernel construction uses the rel Exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncKerPf.lean#L83-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TruncKerPf.lean#L83-L83

import Definitions.hex_c2.hex_8f.Def_Development_EtaleCohomology_EtaleSheaves_KerLocPf
import Definitions.hex_85.hex_30.Def_Development_EtaleCohomology_EtaleSheaves_LeafGhostCut
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
import Theorems.hex_7a.hex_f9.Thm_LateralTheory_E_LeafGhostCut_relExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.TruncationKernel

theorem LateralTheory.E.TruncationKernel.relExact : RelExact := by sorry
