-- Prove2me | Theorems.hex_da.hex_95.Thm_GlobalTheory_CrisCoord_bVL_apply
-- name    : GlobalTheory.CrisCoord.bVL_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:21:01.828773+00:00
-- url     : https://prove2.me/theorems/da95d8c1-2779-52c2-9c1d-82e78797affa
-- title:
--   Cris Coord: b VL apply
-- statement:
--   The Cris Coord construction uses the b VL apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineLatticeBasisSpanInvariants.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CrystallineLatticeBasisSpanInvariants.lean#L81-L83

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_bc.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DcrisSpanTensorBcrisRatStatement
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeBasisSpanInvariants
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
open GlobalTheory GlobalTheory.CrisCoord
variable {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[l] V] [Module ℤ_[l] V]
  [IsScalarTower ℤ_[l] ℚ_[l] V] {d : ℕ}

theorem GlobalTheory.CrisCoord.bVL_apply (T : Submodule ℤ_[l] V) (hT : Submodule.span ℚ_[l] (T : Set V) = ⊤)
    (b : Module.Basis (Fin d) ℤ_[l] T) (i : Fin d) : bVL T hT b i = (b i : V) := by sorry
