-- Prove2me | Theorems.hex_b7.hex_ad.Thm_GlobalTheory_EigRows_exists_local
-- name    : GlobalTheory.EigRows.exists_local
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:01:59.87415+00:00
-- url     : https://prove2.me/theorems/b7ad4330-4095-5b65-a029-6079c9b36d56
-- title:
--   Eig Rows: exists local
-- statement:
--   The Eig Rows construction uses the exists local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGoodRowHeckeOfOcc.lean#L270-L296
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGoodRowHeckeOfOcc.lean#L270-L296

import Mathlib
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_bf.hex_f9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_NHkRow
import Definitions.hex_d2.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeScalarOnSphericalVectors
import Definitions.hex_c9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeEqSmulOfIsot
import Definitions.hex_ea.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowTypeHasSphericalHeckeEigensystem
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankWeightComponentEq
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRowHeckeOfOcc
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_IdemModTwo_exists_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigRows
open IsDedekindDomain NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx
  Formalism.IndefR.RecTie GlobalTheory.Mem.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {R : RealDat D A3.A Ks} {F : Face D A3.A} {X0 : BaseLevelRowSide D}

theorem GlobalTheory.EigRows.exists_local (hL : R.toLevCh.Is A3.A.μ0) (i : Fin D.R.m) {P : HeightOneSpectrum (𝓞 D.host.E)}
    (hP : ∀ PP ∈ R.Pg, PP ≠ P ∧ ¬ Lev.IsConjPl PP P) {k : ℕ} (hk : k ≤ D.R.r) {α : GA D (Wc D i)}
    (hα : IsHeckeAt (Wc D i) P k α) :
    ∃ B, IsDiagOpAt (Wc D i) (levW R F i) (chiW R F i) ∅ P k B ∧ Bridge.IsDC (levTriv R i) α B := by sorry
