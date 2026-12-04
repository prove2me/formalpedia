-- Prove2me | Theorems.hex_c4.hex_bf.Thm_Formalism_L2_SG_Pf_RowForm_LiftRowCohF_ff_gmap_latSpan
-- name    : Formalism.L2.SG.Pf.RowForm.LiftRowCohF.ff_gmap_latSpan
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:44:53.409959+00:00
-- url     : https://prove2.me/theorems/c4bf6b54-fb9c-59d4-9bfd-9bc5ea0f45f5
-- title:
--   Lift Row Coh F: ff gmap lat Span
-- statement:
--   The Lift Row Coh F construction uses the ff gmap lat Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/LiftRowCohF.lean#L178-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/RowFrameCoherence/LiftRowCohF.lean#L178-L189

import Mathlib
import Definitions.hex_02.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohT
import Definitions.hex_25.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_LiftRowCohF
import Theorems.hex_df.hex_59.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_mul__68e6ad09550b
import Theorems.hex_a2.hex_b9.Thm_P2M_PI_UnitaryGroupMassFormula_BetaModX_gmap_mul__e9fd65a91f33
import Theorems.hex_b3.hex_9e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_isom_app
import Theorems.hex_1d.hex_24.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_mem_orth_iff
import Theorems.hex_a9.hex_98.Thm_PI_SRW_mem_orth_iff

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.Saturated
open PI.DCRelEquiv.UnitaryGroupMassFormula (mem_orth_iff isom_app gmap_mul')
open LiftRowCohT
open Formalism.L2.SG.Pf.RowForm.LiftRowCohF
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {e f : Fin r → S.V}

theorem Formalism.L2.SG.Pf.RowForm.LiftRowCohF.ff_gmap_latSpan (ν : S.V ≃ₗ[E] S.V) (aa : Fin r → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
    (v : Fin r → S.V) : Formalism.HermitianLatticesTheory.gmap ν (latSpan aa v) = latSpan aa (fun a => ν (v a)) := by sorry
