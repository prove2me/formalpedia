-- Prove2me | Theorems.hex_9c.hex_91.Thm_UpperTheory_V_Lit_Dr_boundInf
-- name    : UpperTheory.V.Lit.Dr.boundInf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:32:20.768456+00:00
-- url     : https://prove2.me/theorems/9c910c4b-8dc2-516e-8c07-2de9887f23b5
-- title:
--   Dr: bound Inf
-- statement:
--   The Dr construction uses the bound Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/BoundInf.lean#L19-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/DifferentialTranslates/BoundInf.lean#L19-L64

import Definitions.hex_24.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_SecondFromFirstStatement
import Definitions.hex_b4.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_BoundInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr

theorem UpperTheory.V.Lit.Dr.boundInf : BoundInf := by sorry
