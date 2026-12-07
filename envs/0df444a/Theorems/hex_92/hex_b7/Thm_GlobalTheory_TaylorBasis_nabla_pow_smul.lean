-- Prove2me | Theorems.hex_92.hex_b7.Thm_GlobalTheory_TaylorBasis_nabla_pow_smul
-- name    : GlobalTheory.TaylorBasis.nabla_pow_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:19:43.932962+00:00
-- url     : https://prove2.me/theorems/92b767e9-15c3-52d5-bf11-db0529f00c2f
-- title:
--   Taylor Basis: nabla pow smul
-- statement:
--   The Taylor Basis construction uses the nabla pow smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisTaylorFormulaBreuilKisinLattice.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GaloisTaylorFormulaBreuilKisinLattice.lean#L27-L31

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_52.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CauchyProductPartialSumsDvdPowStatement
import Definitions.hex_f3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescEqXPowSmulNablaPowStatement
import Definitions.hex_3a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NablaPowApplySmulLeibnizStatement
import Definitions.hex_b3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescNEqXPowMulIterateDerivativeStatement
import Definitions.hex_9a.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTaylorFormulaBreuilKisinLattice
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
open GlobalTheory GlobalTheory.TaylorBasis

theorem GlobalTheory.TaylorBasis.nabla_pow_smul {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
    {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {P : PhiMod O K l e a ι} (C : Conn P) (k : ℕ)
    (f : ZMod a → K⟦X⟧) (v : Vec K a ι) : (C.nabla ^ k) (f • v) = ∑ p ∈ Finset.range (k + 1),
      (k.choose p : K⟦X⟧) • ((fun τ => (⇑(derivative K))^[p] (f τ)) • (C.nabla ^ (k - p)) v) := by sorry
