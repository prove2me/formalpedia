-- Prove2me | Theorems.hex_c2.hex_ce.Thm_Formalism_L2_Col_Deco_up_f_of_mem
-- name    : Formalism.L2.Col.Deco.up_f_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T06:50:55.504535+00:00
-- url     : https://prove2.me/theorems/c2ced5ab-636c-5cda-bbdc-b92b41b9e7f5
-- title:
--   Deco: up f of mem
-- statement:
--   The Deco construction uses the up f of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1468-L1470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DecoFin.lean#L1468-L1470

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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}

theorem Formalism.L2.Col.Deco.up_f_of_mem (d : Deco E n ST SG) (P : ST) (q : 𝓞 E) (x : Sp E n) {y : Sp E n}
    (hy : y ∈ upN P.1.asIdeal d.N x) : (d.up P q x).f P y = d.f P (q • y) := by sorry
