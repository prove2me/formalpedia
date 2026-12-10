-- Prove2me | Theorems.hex_51.hex_e4.Thm_Formalism_L2_Col_adjacency_level_zero_up
-- name    : Formalism.L2.Col.adjacency_level_zero_up
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T11:30:28.882496+00:00
-- url     : https://prove2.me/theorems/51e4a8e3-d194-5403-b00e-ef41876d690c
-- title:
--   Col: adjacency level zero up
-- statement:
--   The Col construction uses the adjacency level zero up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvC.lean#L49-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedMvC.lean#L49-L57

import Definitions.hex_98.hex_b9.Def_Formalism_LocalToGlobal_Columns_TiedMvG
import Definitions.hex_11.hex_bb.Def_Formalism_LocalToGlobal_Columns_TiedMvB
import Definitions.hex_4b.hex_bb.Def_Formalism_LocalToGlobal_Columns_HermOwed
import Definitions.hex_ab.hex_80.Def_Formalism_LocalToGlobal_Columns_TiedMvC
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : ColRec} {u : D.what₂.Word} {A : CF.AtTTied u} {P : ∀ i hi, CF.LvTied u A i hi} (H : CH.HermCols D) (M : AtTMovesC A P)

theorem Formalism.L2.Col.adjacency_level_zero_up (v : (D.mem u).A.vT) (c : (D.mem u).C.cls 0) (y : ↥(CH.Ld D u 0 c))
    (h : Formalism.L2.Herm.AdStep D.sp.cm.sig D.sp.gram0 (H.lev0 u).U ((H.lev0 u).y c)
      ((H.lev0 u).y ((D.fm u).up 0 v c ((P 0 (Nat.zero_le _)).pr v c (hxLd 0 (Nat.zero_le _) c y))))
      (Formalism.L2.Forms.reGL (Formalism.L2.Forms.rank_eq_first_level D.R).symm _ (M.upG 0 (Nat.zero_le _) v c (hxLd 0 (Nat.zero_le _) c y)).1) (H.vT u v).1) :
    CH.Ad0 D H u c ((D.fm u).up 0 v c (hxPr A P 0 v c y)) (M.toMoves.upG 0 v c y) v := by sorry
