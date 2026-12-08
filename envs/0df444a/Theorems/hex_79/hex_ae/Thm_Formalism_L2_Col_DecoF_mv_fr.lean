-- Prove2me | Theorems.hex_79.hex_ae.Thm_Formalism_L2_Col_DecoF_mv_fr
-- name    : Formalism.L2.Col.DecoF.mv_fr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T01:32:50.925473+00:00
-- url     : https://prove2.me/theorems/79ae054a-ff98-5a2e-8991-b47d5d31bc84
-- title:
--   Deco F: mv fr
-- statement:
--   The Deco F construction uses the mv fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoratedFrameDiagonalTwistDecoration.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoratedFrameDiagonalTwistDecoration.lean#L48-L49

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

theorem Formalism.L2.Col.DecoF.mv_fr (p : DecoF E n ST SG Q) (d' : DecoSet E n ST SG) (P : Q) : (p.mv d').fr P = p.fr P := by sorry
