-- Prove2me | Theorems.hex_8c.hex_45.Thm_MarshallHall_rank_freeProduct_eq_add
-- name    : MarshallHall.rank_freeProduct_eq_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:29:42.489322+00:00
-- url     : https://prove2.me/theorems/8c454bef-356a-5e98-978a-f93296e28b32
-- title:
--   Marshall Hall: rank free Product eq add
-- statement:
--   The rank of a free product of two finitely generated groups is additive.
--
--   The proof is the finite labelled-graph reduction: a minimal null path is
--   handled by a source unfold, a subsequent safe fold, and an explicit
--   monochromatic-vertex contraction.  The resulting strict decrease in
--   the finite graph supplies the strong induction on the number of vertices.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall.lean#L39-L42
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall.lean#L39-L42

import Definitions.hex_dc.hex_b7.Def_MarshallHall_Hall
import Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
import Definitions.hex_04.hex_c8.Def_MarshallHall_GrushkoReduction
import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
import Definitions.hex_3d.hex_60.Def_MarshallHall_GrushkoFoldStep
import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_40.hex_54.Def_MarshallHall_GrushkoUnfold
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
import Definitions.hex_28.hex_db.Def_MarshallHall_GrushkoReductionChain
import Definitions.hex_b6.hex_6d.Def_MarshallHall_GrushkoFull
import Definitions.hex_8b.hex_d5.Def_MarshallHall
set_option autoImplicit true
universe u
open Monoid.Coprod
open MarshallHall

theorem MarshallHall.rank_freeProduct_eq_add {G H : Type u} [Group G] [Group H]
    [Group.FG G] [Group.FG H] :
    Group.rank (G ∗ H) = Group.rank G + Group.rank H := by sorry
