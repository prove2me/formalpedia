-- Prove2me | Theorems.hex_68.hex_28.Thm_Formalism_L2_Col_T_notMem_sq
-- name    : Formalism.L2.Col.T_notMem_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:50:58.008615+00:00
-- url     : https://prove2.me/theorems/6828ffe2-fbe2-5618-85d5-f66c1b12a2f5
-- title:
--   Col: T not Mem sq
-- statement:
--   The Col construction uses the T not Mem sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1933-L1947
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1933-L1947

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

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
open Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X}

theorem Formalism.L2.Col.T_notMem_sq (hPr : Pr.Ok) (u : Pr.Word) (P : Pr.vT u)
    (h : Pr.piT u ∉ P.1.asIdeal ^ 2) : (Pr.T u : 𝓞 X.E) ∉ P.1.asIdeal ^ 2 := by sorry
