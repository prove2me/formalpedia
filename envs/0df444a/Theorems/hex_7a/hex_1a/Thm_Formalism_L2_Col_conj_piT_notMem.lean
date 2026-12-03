-- Prove2me | Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem
-- name    : Formalism.L2.Col.conj_piT_notMem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:50:06.413369+00:00
-- url     : https://prove2.me/theorems/7a1a7974-4a0d-546a-ada4-c9389e05f782
-- title:
--   Col: conj pi T not Mem
-- statement:
--   The Col construction uses the conj pi T not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1860-L1867
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1860-L1867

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

theorem Formalism.L2.Col.conj_piT_notMem (hPr : Pr.Ok) (u : Pr.Word) (P : Pr.vT u) :
    cO X.E (Pr.piT u) ∉ P.1.asIdeal := by sorry
