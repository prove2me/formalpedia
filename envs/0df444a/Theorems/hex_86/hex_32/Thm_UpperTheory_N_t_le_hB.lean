-- Prove2me | Theorems.hex_86.hex_32.Thm_UpperTheory_N_t_le_hB
-- name    : UpperTheory.N.t_le_hB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:21:19.081481+00:00
-- url     : https://prove2.me/theorems/86322920-fa06-5359-9ce9-4199c1200310
-- title:
--   N: t le h B
-- statement:
--   The N construction uses the t le h B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumRow.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/NumRow.lean#L24-L25

import Definitions.hex_5a.hex_76.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowDef
import Definitions.hex_46.hex_f0.Def_Development_AutomorphicArithmetic_ResidueCharacters_CyclotomicWeightExponentLe
import Definitions.hex_66.hex_03.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumSplit
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
import Definitions.hex_7f.hex_52.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N
variable {D : D7}

theorem UpperTheory.N.t_le_hB (L : SizeData₂ D) (P : ParameterChoice' D L) : (D.R.t : ℝ) ≤ RowSmall.hB L := by sorry
