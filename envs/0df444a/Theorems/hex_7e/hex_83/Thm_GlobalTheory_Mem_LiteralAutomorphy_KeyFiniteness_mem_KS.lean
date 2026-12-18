-- Prove2me | Theorems.hex_7e.hex_83.Thm_GlobalTheory_Mem_LiteralAutomorphy_KeyFiniteness_mem_KS
-- name    : GlobalTheory.Mem.LiteralAutomorphy.KeyFiniteness.mem_KS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:09:52.39208+00:00
-- url     : https://prove2.me/theorems/7e83d25e-b471-5995-9e23-80a55bf6d5ae
-- title:
--   Key Finiteness: mem KS
-- statement:
--   The Key Finiteness construction uses the mem KS property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KeyFinitenessGlobal.lean#L56-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/KeyFinitenessGlobal.lean#L56-L67

import Mathlib
import Definitions.hex_a1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteChars
import Definitions.hex_a2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharTrivialOnCongruenceUnitIdelesStatement
import Definitions.hex_14.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayClassGroupIdelicFiniteIndexStatement
import Definitions.hex_bd.hex_53.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GKeyFin
import Definitions.hex_53.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowRatW
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_e8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PositionMv
import Definitions.hex_18.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeyFinitenessGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.RowEx GlobalTheory.Mem.LiteralAutomorphy
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open IsDedekindDomain NumberField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiteralAutomorphy
open GlobalTheory.Mem.LiteralAutomorphy.KeyFiniteness

theorem GlobalTheory.Mem.LiteralAutomorphy.KeyFiniteness.mem_KS {X : Stages} {T : Type} {L : Formalism.IndefR.Links.LevCh X.toD7 T} {sc : GlobalTheory.ChiGrid.Consts}
    (G : GlobalTheory.ChiGrid.GridData L sc) : gkeyOf G ∈ KS X.toD7 sc.cGap := by sorry
