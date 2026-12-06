-- Prove2me | Theorems.hex_d2.hex_18.Thm_GlobalTheory_BSP_SeedT_isUnit_coprime
-- name    : GlobalTheory.BSP.SeedT.isUnit_coprime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:18:13.683653+00:00
-- url     : https://prove2.me/theorems/d2188cd2-f98f-571f-8ea1-b5b41046782c
-- title:
--   Seed T: is Unit coprime
-- statement:
--   The Seed T construction uses the is Unit coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisLogTeichmullerAssociatedSubOneOnDisc.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisLogTeichmullerAssociatedSubOneOnDisc.lean#L62-L74

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_79.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicProperties
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormTeichmullerTiltMinusOneLeStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_cc.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisLogTeichmullerAssociatedSubOneOnDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
noncomputable section
open Filter Topology
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.SeedT
variable (l : ℕ) [hl : Fact l.Prime] {A : Type} [CommRing A] (u : A) (ρ : ℝ≥0)

theorem GlobalTheory.BSP.SeedT.isUnit_coprime (n : ℕ) (h : Nat.Coprime l n) : IsUnit (n : Disc l u ρ) := by sorry
