-- Prove2me | Theorems.hex_ae.hex_d1.Thm_Formalism_L2_Col_eigSum_eq_span_of_basis
-- name    : Formalism.L2.Col.eigSum_eq_span_of_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:00:06.974159+00:00
-- url     : https://prove2.me/theorems/aed15b17-dd22-5435-a886-009a65b076bf
-- title:
--   Col: eig Sum eq span of basis
-- statement:
--   The Col construction uses the eig Sum eq span of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L484-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L484-L495

import Definitions.hex_4f.hex_5f.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAlg
import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Module Module.End Formalism.L2.NCov
variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V] {op : I → End K V}

theorem Formalism.L2.Col.eigSum_eq_span_of_basis [FiniteDimensional K V] (b : Basis J K V) (e : J → I → K)
    (h : ∀ i j, op i (b j) = e j i • b j) (C : (I → K) → Prop) :
    eigSum op C = Submodule.span K (b '' {j | C (e j)}) := by sorry
