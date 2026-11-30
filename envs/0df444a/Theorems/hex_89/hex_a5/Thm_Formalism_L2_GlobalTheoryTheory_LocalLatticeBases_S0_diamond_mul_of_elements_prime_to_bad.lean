-- Prove2me | Theorems.hex_89.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_mul_of_elements_prime_to_bad
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.diamond_mul_of_elements_prime_to_bad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:22:47.468215+00:00
-- url     : https://prove2.me/theorems/89a5bd9b-02c1-5e66-a45a-25ca3ded6308
-- title:
--   S0: diamond mul of elements prime to bad
-- statement:
--   The S0 construction uses the diamond mul of elements prime to bad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/AdelicFunctionRightTranslateDiamond.lean#L122-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/DiagonalSlopes/AdelicFunctionRightTranslateDiamond.lean#L122-L154

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_ad.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdelicFunctionRightTranslateDiamond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.diamond_mul_of_elements_prime_to_bad (Tf : Forms0 D u) (hE : DiamondElementsExist Tf) (hb : ∀ v, (Tf.atT.eV v).1 ∉ badG D) :
    DiaMul0 D u := by sorry
