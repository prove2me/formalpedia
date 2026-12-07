-- Prove2me | Theorems.hex_63.hex_a0.Thm_Formalism_BasicNotions_CmpTie_ainf_to_crystalline_compat
-- name    : Formalism.BasicNotions.CmpTie.ainf_to_crystalline_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:53:23.955893+00:00
-- url     : https://prove2.me/theorems/63a09f5b-a0e1-5fc3-92ce-24ddd4a77858
-- title:
--   Cmp Tie: ainf to crystalline compat
-- statement:
--   The Cmp Tie construction uses the ainf to crystalline compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/CFPlain.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/CFPlain.lean#L71-L73

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_12.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFPlain
import Theorems.hex_50.hex_50.Thm_Formalism_BasicNotions_CmpTie_Compat_aB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
set_option maxRecDepth 20000

theorem Formalism.BasicNotions.CmpTie.ainf_to_crystalline_compat : ∀ a : Ainf l, equivCrystalline l (Per.aB l a) = Per6.aB l a := by sorry
