-- Prove2me | Theorems.hex_59.hex_a2.Thm_Formalism_MainNotions_DIV_projector_statement_of_integrality
-- name    : Formalism.MainNotions.DIV.projector_statement_of_integrality
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:19:41.678772+00:00
-- url     : https://prove2.me/theorems/59a2c39d-a9dc-5ef0-9109-e39bdd89a703
-- title:
--   DIV: projector statement of integrality
-- statement:
--   The DIV construction uses the projector statement of integrality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/ProjectorStatementOfIntegrality.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/ProjectorStatementOfIntegrality.lean#L14-L31

import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_ce.hex_3d.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_ProjectorStatementOfIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV

theorem Formalism.MainNotions.DIV.projector_statement_of_integrality (D : D7) (h1 : AIntO D) (hS : ThetaNormsAndLinks.SupLatticeGroupStable D) : PDVN.ConjugationNormInvariance D := by sorry
