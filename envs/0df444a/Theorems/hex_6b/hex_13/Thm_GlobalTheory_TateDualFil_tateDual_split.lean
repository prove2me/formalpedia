-- Prove2me | Theorems.hex_6b.hex_13.Thm_GlobalTheory_TateDualFil_tateDual_split
-- name    : GlobalTheory.TateDualFil.tateDual_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:41:20.952699+00:00
-- url     : https://prove2.me/theorems/6b13cf4b-4cf9-5f22-b0a4-d574275a332b
-- title:
--   Tate Dual Fil: tate Dual split
-- statement:
--   The Tate Dual Fil construction uses the tate Dual split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateDualDeRhamAndFilZeroDimAll.lean#L168-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TateDualDeRhamAndFilZeroDimAll.lean#L168-L193

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_dc.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankPeriodFunctorCoeffBaseChangeStatement
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExtEmbeddingSplitting
import Definitions.hex_23.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepresentationHomFiniteDimensional
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_5b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.TateDualFil

theorem GlobalTheory.TateDualFil.tateDual_split (l : ℕ) [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (T : LocTied l P AI)
    (K L : FinExt l) (hcard : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥L.1) = finrank ℚ_[l] ↥K.1)
    (W : Type) [AddCommGroup W] [Module ↥L.1 W] [Module ℚ_[l] W] [IsScalarTower ℚ_[l] ↥L.1 W]
    [FiniteDimensional ↥L.1 W] (σ : Representation ↥L.1 ↥(GK K) W)
    (W' : Type) [AddCommGroup W'] [Module ↥L.1 W'] [Module ℚ_[l] W'] [IsScalarTower ℚ_[l] ↥L.1 W']
    [FiniteDimensional ↥L.1 W'] (σ' : Representation ↥L.1 ↥(GK K) W') (n : W →ₗ[↥L.1] W' →ₗ[↥L.1] ↥L.1)
    (hn : Function.Bijective n)
    (hinv : ∀ g x y, n (σ g x) (σ' g y) = ((cycLL (P.PD K) ↥L.1 g : (↥L.1)ˣ) : ↥L.1) * n x y)
    (h : IsDR (P.PD K) σ) :
    IsDR (P.PD K) σ' ∧
      finrank ↥L.1 ↥(DdR (P.PD K) σ' ⊓ FilV (P.PD K) (LL := ↥L.1) (V := W') 0) +
        finrank ↥L.1 ↥(DdR (P.PD K) σ ⊓ FilV (P.PD K) (LL := ↥L.1) (V := W) 0) =
          finrank ↥L.1 ↥(DdR (P.PD K) σ) := by sorry
