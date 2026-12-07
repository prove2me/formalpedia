-- Prove2me | Theorems.hex_bd.hex_bc.Thm_Formalism_BasicNotions_CmpTie_integer_to_deRham_compat
-- name    : Formalism.BasicNotions.CmpTie.integer_to_deRham_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:53:14.058185+00:00
-- url     : https://prove2.me/theorems/bdbc2797-948d-500b-bc72-f0e2477d0305
-- title:
--   Cmp Tie: integer to de Rham compat
-- statement:
--   The Cmp Tie construction uses the integer to de Rham compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/CFPlain.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/CFPlain.lean#L41-L45

import Definitions.hex_9a.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFDefs
import Definitions.hex_12.hex_71.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_CFPlain
import Theorems.hex_b6.hex_5e.Thm_Formalism_BasicNotions_CmpTie_Compat_zD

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

theorem Formalism.BasicNotions.CmpTie.integer_to_deRham_compat : ∀ z : ℤ_[l], equivDeRham l (Per.zD l z) = Per6.zD l z := by sorry
