-- Prove2me | Theorems.hex_a9.hex_c7.Thm_Formalism_L2_Col_DecoSet_sameOn_diagonalTwist
-- name    : Formalism.L2.Col.DecoSet.sameOn_diagonalTwist
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:34:03.700877+00:00
-- url     : https://prove2.me/theorems/a9c75768-53e7-571e-a2c0-c7a74879880b
-- title:
--   Deco Set: same On diagonal Twist
-- statement:
--   The Deco Set construction uses the same On diagonal Twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoratedFrameDiagonalTwistDecoration.lean#L66-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoratedFrameDiagonalTwistDecoration.lean#L66-L67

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

theorem Formalism.L2.Col.DecoSet.sameOn_diagonalTwist (B : Finset (HeightOneSpectrum (𝓞 E))) (P : ST) (a : (𝓞 E ⧸ P.1.asIdeal)ˣ) (d : DecoSet E n ST SG) :
    DecoSet.SameOn B d (d.dia1 P a) := by sorry
