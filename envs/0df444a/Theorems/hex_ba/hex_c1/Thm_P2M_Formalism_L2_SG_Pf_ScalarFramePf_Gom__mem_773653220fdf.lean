-- Prove2me | Theorems.hex_ba.hex_c1.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_Gom__mem_773653220fdf
-- name    : P2M_Formalism_L2_SG_Pf_ScalarFramePf_Gom__mem_773653220fdf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:49.331327+00:00
-- url     : https://prove2.me/theorems/bac15608-bf53-5f94-b776-04b21d401309
-- title:
--   P2 M Formalism L2 SG Pf Scalar Frame Pf Gom  mem 773653220fdf: P2 M Formalism L2 SG Pf Scalar Frame Pf Gom  mem 773653220fdf
-- statement:
--   The P2 M Formalism L2 SG Pf Scalar Frame Pf Gom  mem 773653220fdf construction uses the P2 M Formalism L2 SG Pf Scalar Frame Pf Gom  mem 773653220fdf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfJ.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfJ.lean#L41-L42

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfI
import Definitions.hex_ae.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfJ
import Theorems.hex_9a.hex_6b.Thm_PI_PairCorankPos_W_hT_swap
import Theorems.hex_81.hex_88.Thm_PI_ScalarPairDr_W_fvec_castSucc
import Theorems.hex_08.hex_44.Thm_PI_ScalarPairDr_W_fvec_last
import Theorems.hex_9d.hex_a7.Thm_PI_ScalarPairDr_W_hT_smul_left
import Theorems.hex_35.hex_e5.Thm_PI_ScalarPairDr_W_hT_swap
import Theorems.hex_be.hex_06.Thm_PI_ScalarPairDr_W_mem_orth
import Theorems.hex_b1.hex_f4.Thm_PI_ScalarPairDr_W_mem_orth_Xplus
import Theorems.hex_0e.hex_6c.Thm_PI_ScalarPairDr_W_orth_orth
import Theorems.hex_23.hex_86.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_castSucc
import Theorems.hex_a3.hex_a5.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_last
import Theorems.hex_6a.hex_62.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_mem_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
open PI.ScalarPairDr.W (mem_orth hT_swap orth_orth fvec_castSucc fvec_last mem_orth_Xplus hT_smul_left)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Λ : Submodule (𝓞 D.host.E) (VS D).V) {T T' : D.host.E}

theorem P2M_Formalism_L2_SG_Pf_ScalarFramePf_Gom__mem_773653220fdf (u v : Fin (D.R.rS + 1) → (VS D).V) : Gom' u v ∈ Submodule.span D.host.E (Set.range v) := by sorry

alias «Formalism».«L2».«SG».«Pf».«ScalarFramePf».«Gom'_mem» := P2M_Formalism_L2_SG_Pf_ScalarFramePf_Gom__mem_773653220fdf
