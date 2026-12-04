-- Prove2me | Theorems.hex_8f.hex_1d.Thm_GlobalTheory_BKLim_Frame_triv_isCr
-- name    : GlobalTheory.BKLim.Frame.triv_isCr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:03:24.439336+00:00
-- url     : https://prove2.me/theorems/8f1dc9df-2a3d-58cb-9812-4ebd953c40b5
-- title:
--   Frame: triv is Cr
-- statement:
--   The Frame construction uses the triv is Cr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TrivIsCr.lean#L196-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TrivIsCr.lean#L196-L196

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc Matrix
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BKLim
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
variable {bk : BK K} {N d : ℕ} {ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]}

theorem GlobalTheory.BKLim.Frame.triv_isCr (bk : BK K) (d : ℕ) : (Frame.triv bk d).IsCr := by sorry
