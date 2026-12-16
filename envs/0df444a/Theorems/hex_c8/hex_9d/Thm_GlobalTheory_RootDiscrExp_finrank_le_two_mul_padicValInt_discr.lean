-- Prove2me | Theorems.hex_c8.hex_9d.Thm_GlobalTheory_RootDiscrExp_finrank_le_two_mul_padicValInt_discr
-- name    : GlobalTheory.RootDiscrExp.finrank_le_two_mul_padicValInt_discr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:04:35.11803+00:00
-- url     : https://prove2.me/theorems/c89d8110-e9d9-5827-847f-e92b095bb106
-- title:
--   Root Discr Exp: finrank le two mul padic Val Int discr
-- statement:
--   The Root Discr Exp construction uses the finrank le two mul padic Val Int discr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeTwoMulPadicValIntDiscr.lean#L15-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeTwoMulPadicValIntDiscr.lean#L15-L72

import Mathlib
import Definitions.hex_db.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemPass
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_64.hex_f7.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModDefs
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_7c.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_PadicValNatAbsNormEqZero
import Definitions.hex_60.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeTwoMulPadicValIntDiscr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UniqueFactorizationMonoid
open GlobalTheory GlobalTheory.RootDiscrExp
open ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf

theorem GlobalTheory.RootDiscrExp.finrank_le_two_mul_padicValInt_discr (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (p : ℕ)
    (hp : p.Prime) (hd : (p : ℤ) ∣ discr E) : Module.finrank ℚ E ≤ 2 * padicValInt p (discr E) := by sorry
