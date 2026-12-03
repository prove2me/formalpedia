-- Prove2me | Theorems.hex_4b.hex_55.Thm_Formalism_L2_Col_eq_of_occurs_of_le
-- name    : Formalism.L2.Col.eq_of_occurs_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:59:54.643007+00:00
-- url     : https://prove2.me/theorems/4b55717b-4522-58ca-9ab1-676cf51699f9
-- title:
--   Col: eq of occurs of le
-- statement:
--   The Col construction uses the eq of occurs of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/HeckeSp.lean#L46-L48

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
variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
variable {op : I → End K V}

theorem Formalism.L2.Col.eq_of_occurs_of_le {x : I → K} (hx : Occurs op x) {i : I} {a : K}
    (h : eigAt op x ≤ (op i).maxGenEigenspace a) : x i = a := by sorry
