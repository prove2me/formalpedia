-- Prove2me | Theorems.hex_d0.hex_9b.Thm_Formalism_L2_Col_autLcm_dvd_dGamAut
-- name    : Formalism.L2.Col.autLcm_dvd_dGamAut
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:50:12.954953+00:00
-- url     : https://prove2.me/theorems/d09b2159-e674-5654-b5df-d6a863e7ae57
-- title:
--   Col: aut Lcm dvd d Gam Aut
-- statement:
--   The Col construction uses the aut Lcm dvd d Gam Aut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DGamAut.lean#L175-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/DGamAut.lean#L175-L177

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_c5.hex_03.Def_Formalism_LocalToGlobal_Columns_InputsLemmas
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_6a.hex_e2.Def_Formalism_LocalToGlobal_Columns_DGamAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.HermitianLatticesTheory
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {X : Fields} {R : Ranks}

theorem Formalism.L2.Col.autLcm_dvd_dGamAut (hX : X.Ok) {n : ℕ} (hn : n ≤ R.N R.m) : autLcm X.E n ∣ dGamAut X R := by sorry
