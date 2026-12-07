-- Prove2me | Theorems.hex_d3.hex_3b.Thm_GlobalTheory_BK_Hom_frob_ldiv_eq
-- name    : GlobalTheory.BK.Hom.frob_ldiv_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:42.472386+00:00
-- url     : https://prove2.me/theorems/d33bd1f9-c975-5e92-a61c-cbea0adafc7a
-- title:
--   Hom: frob ldiv eq
-- statement:
--   The Hom construction uses the frob ldiv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobMemLeftDivisorSetPhiModuleHom.lean#L94-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobMemLeftDivisorSetPhiModuleHom.lean#L94-L101

import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_f6.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BddOfMemLdivSet
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobMemLeftDivisorSetPhiModuleHom
import Theorems.hex_b9.hex_eb.Thm_GlobalTheory_ExpImage_Lifts_frob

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
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Hom
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fact l.Prime]
  {P : PhiMod O K l e a ι} {Q : PhiMod O K l e a κ}

theorem GlobalTheory.BK.Hom.frob_ldiv_eq (F : Hom P Q) (τ : ZMod a) {h : K⟦X⟧} {Y : Matrix ι κ K⟦X⟧}
    (hY : Y * F.mat (τ - 1) = h • (1 : Matrix ι ι K⟦X⟧)) :
    P.mx τ * Y.map (frob K l) * Q.mxInv τ * F.mat τ = frob K l h • (1 : Matrix ι ι K⟦X⟧) := by sorry
