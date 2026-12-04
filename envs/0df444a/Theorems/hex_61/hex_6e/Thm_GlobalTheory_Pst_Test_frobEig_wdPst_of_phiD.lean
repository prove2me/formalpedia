-- Prove2me | Theorems.hex_61.hex_6e.Thm_GlobalTheory_Pst_Test_frobEig_wdPst_of_phiD
-- name    : GlobalTheory.Pst.Test.frobEig_wdPst_of_phiD
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T05:33:07.519723+00:00
-- url     : https://prove2.me/theorems/616eca9f-32b5-5041-b400-1c262ec944c3
-- title:
--   Test: frob Eig wd Pst of phi D
-- statement:
--   The Test construction uses the frob Eig wd Pst of phi D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/WdPstCycRepNeTrivWD.lean#L144-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/WdPstCycRepNeTrivWD.lean#L144-L167

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_49.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfWdMkPhiDPow
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Definitions.hex_4a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsKurOfActStFixed
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalPrimeAinf
import Definitions.hex_c1.hex_89.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdPstCycRepNeTrivWD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.Test
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (ι : Om l ≃+* ℂ)
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
  [IsAlgClosure E Ω] {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  (Bw : LocBridge l E Ω (Dec (F := E) A) O) (h : IsPlaceOver A w) (hj : Induces Bw) (LL : FinExt l)
variable {LL} {V : Type} [AddCommGroup V] [Module ↥LL.1 V] [Module ℚ_[l] V]
  [IsScalarTower ℚ_[l] ↥LL.1 V] (ρ : Representation ↥LL.1 ↥(GK Bw.Kw) V) (x : ↥(Dpst P ρ))

theorem GlobalTheory.Pst.Test.frobEig_wdPst_of_phiD [FiniteDimensional ↥LL.1 V] (h1 : finrank ↥LL.1 V = 1) (hV : IsPst P ρ)
    (hx : ∀ g, actD P ρ g x = x) (hφ : ∀ n : ℕ, (phiD P ρ ^ n) x = ((l : ↥LL.1)⁻¹ ^ n) • x)
    (hv : wdMk P ι ρ x ≠ 0) : (wdPst P ι Bw h hj ρ).frobEig = {((normV w : ℕ) : ℂ)} := by sorry
