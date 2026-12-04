-- Prove2me | Theorems.hex_78.hex_3a.Thm_GlobalTheory_NL_WachMat_X_pow_dvd_rescale
-- name    : GlobalTheory.NL.WachMat.X_pow_dvd_rescale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:37:33.250974+00:00
-- url     : https://prove2.me/theorems/783af8c8-8af1-536c-a3c5-96fcc36e51db
-- title:
--   Wach Mat: X pow dvd rescale
-- statement:
--   The Wach Mat construction uses the X pow dvd rescale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapConstantCoeffEqOne.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapConstantCoeffEqOne.lean#L23-L26

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_f0.hex_da.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ApplyLayers
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_c0.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionLawsOfRootsOfUnity
import Definitions.hex_4e.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingsCyclotomic
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WachMat
open PowerSeries
variable {L : Type} [Field L] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.NL.WachMat.X_pow_dvd_rescale (u : L) (f : L⟦X⟧) (a : ℕ) (h : X ^ a ∣ f) : X ^ a ∣ rescale u f := by sorry
