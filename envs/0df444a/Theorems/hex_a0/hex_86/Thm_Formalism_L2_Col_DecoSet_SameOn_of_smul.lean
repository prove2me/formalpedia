-- Prove2me | Theorems.hex_a0.hex_86.Thm_Formalism_L2_Col_DecoSet_SameOn_of_smul
-- name    : Formalism.L2.Col.DecoSet.SameOn.of_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:32:37.84947+00:00
-- url     : https://prove2.me/theorems/a086c6fc-cfd2-57d5-85dc-08afdb5c649d
-- title:
--   Same On: of smul
-- statement:
--   The Same On construction uses the of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoratedFrameDiagonalTwistDecoration.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoratedFrameDiagonalTwistDecoration.lean#L26-L29

import Definitions.hex_d4.hex_29.Def_Formalism_LocalToGlobal_Columns_RecChainYUnfPol
import Definitions.hex_42.hex_e1.Def_Formalism_LocalToGlobal_Columns_DecoratedFrameDiagonalTwistDecoration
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

theorem Formalism.L2.Col.DecoSet.SameOn.of_smul {B : Finset (HeightOneSpectrum (𝓞 E))} {d d' : DecoSet E n ST SG} (a : UF E n × GLG E n SG)
    (h : DecoSet.SameOn B (a • d) (a • d')) : DecoSet.SameOn B d d' := by sorry
