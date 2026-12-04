-- Prove2me | Theorems.hex_ab.hex_1a.Thm_P2M_Formalism_L2_Col_GSD_Rat_pos__eddd721971c0
-- name    : P2M_Formalism_L2_Col_GSD_Rat_pos__eddd721971c0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:07:35.700725+00:00
-- url     : https://prove2.me/theorems/ab1a1876-40aa-5df2-a279-8fac68b4539e
-- title:
--   P2 M Formalism L2 Col GSD Rat pos  eddd721971c0: P2 M Formalism L2 Col GSD Rat pos  eddd721971c0
-- statement:
--   The P2 M Formalism L2 Col GSD Rat pos  eddd721971c0 construction uses the P2 M Formalism L2 Col GSD Rat pos  eddd721971c0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzColLatOneLattice.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzColLatOneLattice.lean#L81-L82

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}

theorem P2M_Formalism_L2_Col_GSD_Rat_pos__eddd721971c0 (R : S.Rat) (v : InfinitePlace K) :
    (Matrix.of fun i j => v.embedding (S.pair (S.bV i) (S.bV j))).PosDef := by sorry

alias «Formalism».«L2».«Col».«GSD».«Rat».«pos'» := P2M_Formalism_L2_Col_GSD_Rat_pos__eddd721971c0
