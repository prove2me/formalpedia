-- Prove2me | Theorems.hex_b9.hex_ec.Thm_UpperTheory_CBC_SGalAdEx_holds
-- name    : UpperTheory.CBC.SGalAdEx_holds
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T11:11:23.685188+00:00
-- url     : https://prove2.me/theorems/b9ec6bdf-3f57-5104-a0ce-e1ffa6dc8955
-- title:
--   CBC: SGal Ad Ex holds
-- statement:
--   The CBC construction uses the SGal Ad Ex holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSGalAdEx.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSGalAdEx.lean#L133-L137

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_cd.hex_74.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSGalAdEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V.Af
open UpperTheory.CBC.GaloisActionOnAdeles

theorem UpperTheory.CBC.SGalAdEx_holds : UpperTheory.CBC.SGalAdEx := by sorry
