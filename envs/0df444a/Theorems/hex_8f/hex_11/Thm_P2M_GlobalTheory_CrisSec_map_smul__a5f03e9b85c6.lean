-- Prove2me | Theorems.hex_8f.hex_11.Thm_P2M_GlobalTheory_CrisSec_map_smul__a5f03e9b85c6
-- name    : P2M_GlobalTheory_CrisSec_map_smul__a5f03e9b85c6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:49:53.549382+00:00
-- url     : https://prove2.me/theorems/8f1141c5-4007-556a-9cdc-30b5523cd718
-- title:
--   P2 M Global Theory Cris Sec map smul  a5f03e9b85c6: P2 M Global Theory Cris Sec map smul  a5f03e9b85c6
-- statement:
--   The P2 M Global Theory Cris Sec map smul  a5f03e9b85c6 construction uses the P2 M Global Theory Cris Sec map smul  a5f03e9b85c6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusSectionAcrisBreuilKisin.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFrobeniusSectionAcrisBreuilKisin.lean#L26-L27

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_c4.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisTorsionFreeCompleteFrobeniusProperties
import Definitions.hex_50.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowDvdTiltUniformizerPowAcrisEventually
import Definitions.hex_d9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusSectionAcrisBreuilKisin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.CrisSec
open Matrix
variable {R : Type} [CommRing R] {d : ℕ}

theorem P2M_GlobalTheory_CrisSec_map_smul__a5f03e9b85c6 (φ : R →+* R) (c : R) (M : Matrix (Fin d) (Fin d) R) : (c • M).map φ = φ c • M.map φ := by sorry

alias «GlobalTheory».«CrisSec».«map_smul'» := P2M_GlobalTheory_CrisSec_map_smul__a5f03e9b85c6
