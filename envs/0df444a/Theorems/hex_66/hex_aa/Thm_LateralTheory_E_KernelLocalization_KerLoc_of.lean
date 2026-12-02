-- Prove2me | Theorems.hex_66.hex_aa.Thm_LateralTheory_E_KernelLocalization_KerLoc_of
-- name    : LateralTheory.E.KernelLocalization.KerLoc_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T16:36:17.057559+00:00
-- url     : https://prove2.me/theorems/66aa8058-e418-5b04-b875-eae7f9e3c3a2
-- title:
--   Kernel Localization: Ker Loc of
-- statement:
--   The Kernel Localization construction uses the Ker Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KerLocOf.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KerLocOf.lean#L11-L19

import Definitions.hex_a0.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_BijOfIso
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
import Definitions.hex_9b.hex_7e.Def_Development_EtaleCohomology_EtaleSheaves_LocalDescent_DescLocOf
import Definitions.hex_b0.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_KerLocOf
import Theorems.hex_8a.hex_ee.Thm_LateralTheory_E_KerLocPf_KerLoc_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.KernelLocalization

theorem LateralTheory.E.KernelLocalization.KerLoc_of (hC : Coprod) (hD : LateralTheory.E.TruncationKernel.RelDesc) : KerLoc := by sorry
