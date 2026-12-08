-- Prove2me | Theorems.hex_5e.hex_a2.Thm_Formalism_L2_Col_DecoF_decoratedFrame_diagonalTwist_smul
-- name    : Formalism.L2.Col.DecoF.decoratedFrame_diagonalTwist_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:33:59.757993+00:00
-- url     : https://prove2.me/theorems/5ea23b1a-6888-5a15-98aa-e8e3ec3b5541
-- title:
--   Deco F: decorated Frame diagonal Twist smul
-- statement:
--   The Deco F construction uses the decorated Frame diagonal Twist smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoratedFrameDiagonalTwistDecoration.lean#L96-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoratedFrameDiagonalTwistDecoration.lean#L96-L97

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
import Theorems.hex_5e.hex_9d.Thm_Formalism_L2_Col_Deco_IsDnA_dia1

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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.DecoF.decoratedFrame_diagonalTwist_smul (P : ST) (a : (𝓞 E ⧸ P.1.asIdeal)ˣ) (g : UF E n × GLG E n SG × GLQ E n Q) (p : DecoF E n ST SG Q) :
    (g • p).dia1 P a = g • p.dia1 P a := by sorry
