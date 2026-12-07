-- Prove2me | Theorems.hex_4d.hex_67.Thm_GlobalTheory_BKExact_isExactTriple_of_isSESLat
-- name    : GlobalTheory.BKExact.isExactTriple_of_isSESLat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:05:08.455091+00:00
-- url     : https://prove2.me/theorems/4d679544-e005-5323-afdd-c0c47144be96
-- title:
--   BKExact: is Exact Triple of is SESLat
-- statement:
--   The BKExact construction uses the is Exact Triple of is SESLat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsExactTripleBreuilKisinOfShortExactLattices.lean#L200-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsExactTripleBreuilKisinOfShortExactLattices.lean#L200-L202

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_b2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteLengthCokerOfSurjectiveModUniformizerStatement
import Definitions.hex_d1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitCoeffWittTiltRelationStatement
import Definitions.hex_6d.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PhiModuleHomShortExactSplitWittTiltStatement
import Definitions.hex_75.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameSettingGroupActionCompatStatement
import Definitions.hex_1c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsExactTripleBreuilKisinOfShortExactLattices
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
open GlobalTheory GlobalTheory.BKExact

theorem GlobalTheory.BKExact.isExactTriple_of_isSESLat : ∀ (l : ℕ) [Fact l.Prime] (a e : ℕ) [NeZero a] [NeZero e] (ϖ : PiSys l e) (LL : FinExt l) [HasUnr a LL] [TameDescentExponentData ↥LL.1 l e a] (ι : Type) [Fintype ι] [DecidableEq ι] (κ : Type) [Fintype κ] [DecidableEq κ] (μ : Type) [Fintype μ] [DecidableEq μ] (P₀ : PhiMod ↥(OL LL) ↥LL.1 l e a ι) (P₁ : PhiMod ↥(OL LL) ↥LL.1 l e a κ) (P₂ : PhiMod ↥(OL LL) ↥LL.1 l e a μ) (T₀ T₁ T₂ : QLat LL) (I₀ : Ident (thetaW a LL) ϖ P₀ T₀) (I₁ : Ident (thetaW a LL) ϖ P₁ T₁) (I₂ : Ident (thetaW a LL) ϖ P₂ T₂) (f : LatHom T₀.L T₁.L) (g : LatHom T₁.L T₂.L) (F : GlobalTheory.BK.Hom P₀ P₁) (G : GlobalTheory.BK.Hom P₁ P₂), IsSESLat (Qp := ℚ_[l]) f g → IsMapOf I₀ I₁ f F → IsMapOf I₁ I₂ g G → IsExactTriple F G := by sorry
