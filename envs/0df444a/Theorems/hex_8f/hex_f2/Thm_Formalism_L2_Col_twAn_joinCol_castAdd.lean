-- Prove2me | Theorems.hex_8f.hex_f2.Thm_Formalism_L2_Col_twAn_joinCol_castAdd
-- name    : Formalism.L2.Col.twAn_joinCol_castAdd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:21:48.423275+00:00
-- url     : https://prove2.me/theorems/8ff297aa-f061-51ce-974c-2f5d46e40009
-- title:
--   Col: tw An join Col cast Add
-- statement:
--   The Col construction uses the tw An join Col cast Add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L140-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L140-L159

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}

theorem Formalism.L2.Col.twAn_joinCol_castAdd {n' c' n c : ℕ} (x₀ : HomE E n' n) (y' : Sp E n) (s : Fin n') :
    joinCol (c' := c') (c := c) x₀ y' (Pi.single (Fin.castAdd c' s) (1 : E)) = Loc.inX E n c (x₀ (Pi.single s 1)) := by sorry
