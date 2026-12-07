-- Prove2me | Theorems.hex_a0.hex_c7.Thm_GlobalTheory_ExtGood_isGood_mono
-- name    : GlobalTheory.ExtGood.isGood_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:31:28.419934+00:00
-- url     : https://prove2.me/theorems/a0c75a69-978d-55ad-9eef-5811d90a99e4
-- title:
--   Ext Good: is Good mono
-- statement:
--   The Ext Good construction uses the is Good mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExtensionLatticeIsCrysTameTypeWithJumps.lean#L29-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExtensionLatticeIsCrysTameTypeWithJumps.lean#L29-L39

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_10.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotentialPhiSub
import Definitions.hex_d3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesSubsetAdmissibleOfGoodO
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
import Definitions.hex_26.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdaptedOfSurjective
import Definitions.hex_d2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineOfExtensionLatticeStatement
import Definitions.hex_43.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTypeOfExtensionLatticeStatement
import Definitions.hex_d6.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineExtensionOfJumpsStatement
import Definitions.hex_75.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionLatticeIsCrysTameTypeWithJumps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.ExtGood
variable {l : ℕ} [Fact l.Prime] {a e : ℕ} [NeZero a] [NeZero e] (ϖ : PiSys l e) {LL : FinExt l}
  [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (Pl : LocPrime l)

theorem GlobalTheory.ExtGood.isGood_mono (T : QLat LL) {Sig : Finset (ZMod e)} {U : Finset ℤ} (h : IsGood a ϖ Pl T {0} {0})
    (hS : (0 : ZMod e) ∈ Sig) (hU : (0 : ℤ) ∈ U) : IsGood a ϖ Pl T Sig U := by sorry
