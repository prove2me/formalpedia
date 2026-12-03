-- Prove2me | Theorems.hex_99.hex_8d.Thm_Formalism_L2_Col_T_unif
-- name    : Formalism.L2.Col.T_unif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:50:13.298718+00:00
-- url     : https://prove2.me/theorems/998dc44f-11d6-5e59-9bfe-3efc9b6516d0
-- title:
--   Col: T unif
-- statement:
--   The Col construction uses the T unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L2441-L2443
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L2441-L2443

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

theorem Formalism.L2.Col.T_unif (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (P : Pr.vT u) :
    (Pr.T u : 𝓞 X.E) ∈ P.1.asIdeal ∧ (Pr.T u : 𝓞 X.E) ∉ P.1.asIdeal ^ 2 := by sorry
