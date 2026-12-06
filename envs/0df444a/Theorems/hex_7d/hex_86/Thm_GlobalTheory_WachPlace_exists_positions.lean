-- Prove2me | Theorems.hex_7d.hex_86.Thm_GlobalTheory_WachPlace_exists_positions
-- name    : GlobalTheory.WachPlace.exists_positions
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:23:43.575319+00:00
-- url     : https://prove2.me/theorems/7d869664-4f91-5547-96b4-d4253e77c46f
-- title:
--   Wach Place: exists positions
-- statement:
--   The Wach Place construction uses the exists positions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSlotsGlobal.lean#L124-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSlotsGlobal.lean#L124-L203

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_b3.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGapNonemptyAndRecordNonempty
import Definitions.hex_7c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHwFonCmpTies
import Definitions.hex_3c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachRingFactsUnramifiedLevelOneStatement
import Definitions.hex_97.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantWachModuleBasisOfNonnegJumpsStatement
import Definitions.hex_cd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixCofactorEqQPowFrameStatement
import Definitions.hex_18.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactorStatement
import Definitions.hex_e4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWachModuleMapMatrixReductionCommStatement
import Definitions.hex_1c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WachModuleMapMatrixCompMulStatement
import Definitions.hex_32.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankReducedLetterMatrixEqRankModMaximalStatement
import Definitions.hex_be.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContinuousCrystallineMatrixRepOfIntertwinesDetStatement
import Definitions.hex_ff.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatGoodOfBlockExtensionTwistStatement
import Definitions.hex_88.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedLocalSituationOfEmbeddingStatement
import Definitions.hex_a5.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSlotsGlobal
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.CohomologicalDescent Formalism.CohomologicalDescent.HeightDescentMinors Formalism.CohomologicalDescent.FrobeniusPeriodChange IsLocalRing GlobalTheory.WachPlace
open GlobalTheory GlobalTheory.WachPlace
variable {D : D7} {HW : HWOf D.loc} (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) {l : ℕ} [Fact l.Prime]
  {K LL : FinExt l} (hA : CaseA K LL)
include F Cm
set_option maxHeartbeats 1000000

theorem GlobalTheory.WachPlace.exists_positions {n t h R : ℕ} {r : ↥(GK K) →* GL (Fin n) ↥(OL LL)} {ψ : Fin t → ↥(GK K) →* GL (Fin 1) ↥(OL LL)}
    {U : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Fin n → ℤ} {wt : Fin t → ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ℤ}
    (hr : MatGood (D.loc l) ((HW l).W K 1 LL hA.2.2).emb r fun i => Finset.univ.val.map (U i)) (hU : ∀ i a, 0 ≤ U i a ∧ U i a ≤ h)
    (hψ : ∀ s, MatGood (D.loc l) ((HW l).W K 1 LL hA.2.2).emb (ψ s) fun i => {wt s i}) (hwt : ∀ s i, 0 ≤ wt s i ∧ wt s i ≤ h)
    {x : GalMats ↥(GK K) ↥(OL LL) n t R} {rs : Fin t → Fin R} {dim : Fin (R + 1) → ℕ}
    (hx : x.Chain (residue ↥(OL LL)) r ψ rs dim) {u : ℤ_[l]ˣ} {c : ℤ_[l]} {un : (↥(OL LL))⟦X⟧} {ζ : ↥(OL LL)}
    {jj : ℕ → (↥(OL LL))⟦X⟧ →+* (↥LL.1)⟦X⟧} (hu : (u : ℤ_[l]) = 1 + (l : ℤ_[l]) * c) (hun : IsUn l ↥(OL LL) (u : ℤ_[l]) un)
    (hζ : IsPrimitiveRoot ζ l) (hjj : ∀ a ∈ Finset.Ioo 0 l, IsExpAt (OL LL).val.toRingHom (ζ ^ a) (jj a)) :
    ∃ (N : Lat (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) n ↥(OL LL)) (Nψ : Fin t → Lat (ZMod (Module.finrank ℚ_[l] ↥(K0 K))) 1 ↥(OL LL)) (y : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → Slot (ResidueField ↥(OL LL)) n t R), ∀ i,
      LatAt l (N.P i) (N.D i) (N.Th i) h u (U i) (OL LL).val.toRingHom jj ∧
      (∀ s, LatAt l ((Nψ s).P i) ((Nψ s).D i) ((Nψ s).Th i) h u (fun _ => wt s i) (OL LL).val.toRingHom jj) ∧
      (y i).Chain (y (i - 1)) l (PowerSeries.map (residue ↥(OL LL)) un) ((N.P i).map (PowerSeries.map (residue ↥(OL LL)))) ((N.D i).map (PowerSeries.map (residue ↥(OL LL)))) (fun s => ((Nψ s).P i).map (PowerSeries.map (residue ↥(OL LL))))
        (fun s => ((Nψ s).D i).map (PowerSeries.map (residue ↥(OL LL)))) rs dim := by sorry
