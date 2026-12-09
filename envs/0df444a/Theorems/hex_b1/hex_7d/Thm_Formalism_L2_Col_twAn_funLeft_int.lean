-- Prove2me | Theorems.hex_b1.hex_7d.Thm_Formalism_L2_Col_twAn_funLeft_int
-- name    : Formalism.L2.Col.twAn_funLeft_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T17:23:32.560797+00:00
-- url     : https://prove2.me/theorems/b17dd69c-5014-50a9-8eb5-64dc0c7b291b
-- title:
--   Col: tw An fun Left int
-- statement:
--   The Col construction uses the tw An fun Left int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L241-L244
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ChainTwAn.lean#L241-L244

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

theorem Formalism.L2.Col.twAn_funLeft_int {n' c' : ℕ} (s : Fin (n' + c')) (l : Fin n') :
    IntAt P (LinearMap.funLeft E E (Fin.castAdd c') (Pi.single s (1 : E)) l) := by sorry
