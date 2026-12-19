-- Prove2me | Theorems.hex_6a.hex_d8.Thm_UpperTheory_N_starS
-- name    : UpperTheory.N.starS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T03:19:21.423322+00:00
-- url     : https://prove2.me/theorems/6ad879c2-4329-5712-b554-936c100c2557
-- title:
--   N: star S
-- statement:
--   The N construction uses the star S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/StarS.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/StarS.lean#L6-L8

import Definitions.hex_85.hex_7a.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowAtOfSetup
import Definitions.hex_af.hex_b8.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowGlue
import Definitions.hex_26.hex_76.Def_Development_AutomorphicArithmetic_ResidueCharacters_StarS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink

theorem UpperTheory.N.starS (hP : Hypotheses₂) : UpperTheory.N.StarSF := by sorry
