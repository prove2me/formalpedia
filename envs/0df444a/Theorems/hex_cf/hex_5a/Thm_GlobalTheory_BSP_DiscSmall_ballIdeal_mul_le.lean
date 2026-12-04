-- Prove2me | Theorems.hex_cf.hex_5a.Thm_GlobalTheory_BSP_DiscSmall_ballIdeal_mul_le
-- name    : GlobalTheory.BSP.DiscSmall.ballIdeal_mul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:06:22.803915+00:00
-- url     : https://prove2.me/theorems/cf5a7487-61e8-5729-abdb-b8d99033d533
-- title:
--   Disc Small: ball Ideal mul le
-- statement:
--   The Disc Small construction uses the ball Ideal mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormBaseRingToClosedDiscJPowSmall.lean#L16-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormBaseRingToClosedDiscJPowSmall.lean#L16-L20

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_68.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormBaseRingToClosedDiscJPowSmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscSmall

theorem GlobalTheory.BSP.DiscSmall.ballIdeal_mul_le {l : ℕ} {A : Type} [CommRing A] {u : A} {ρ : ℝ≥0} {r s : ℝ} (hr : 0 ≤ r) :
    ballIdeal l u ρ r * ballIdeal l u ρ s ≤ ballIdeal l u ρ (r * s) := by sorry
