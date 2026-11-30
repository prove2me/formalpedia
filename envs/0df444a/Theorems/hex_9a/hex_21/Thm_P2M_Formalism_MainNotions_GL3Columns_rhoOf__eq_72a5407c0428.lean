-- Prove2me | Theorems.hex_9a.hex_21.Thm_P2M_Formalism_MainNotions_GL3Columns_rhoOf__eq_72a5407c0428
-- name    : P2M_Formalism_MainNotions_GL3Columns_rhoOf__eq_72a5407c0428
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:18:55.708578+00:00
-- url     : https://prove2.me/theorems/9a2192d6-8e13-52e0-8c2c-96261cb719ac
-- title:
--   P2 M Formalism Main Notions GL3 Columns rho Of  eq 72a5407c0428: P2 M Formalism Main Notions GL3 Columns rho Of  eq 72a5407c0428
-- statement:
--   The P2 M Formalism Main Notions GL3 Columns rho Of  eq 72a5407c0428 construction uses the P2 M Formalism Main Notions GL3 Columns rho Of  eq 72a5407c0428 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Columns.lean#L44-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GL3Columns.lean#L44-L44

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_34.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_KerTiesI
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GL3Columns
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.StandardLatticesGL3

theorem P2M_Formalism_MainNotions_GL3Columns_rhoOf__eq_72a5407c0428 (D : D7) (mt : ℕ → D.Dt →* ℂˣ) (i : ℕ) : rhoOf' D mt i = rhoA' D (mt (i + 1)) (D.R.N i) := by sorry

alias «Formalism».«MainNotions».«GL3Columns».«rhoOf'_eq» := P2M_Formalism_MainNotions_GL3Columns_rhoOf__eq_72a5407c0428
