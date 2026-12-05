-- Prove2me | Theorems.hex_8e.hex_4e.Thm_P2M_GlobalTheory_CompanionTheory_AdelEqProof_cpt__twConj_aa48c22f7bf6
-- name    : P2M_GlobalTheory_CompanionTheory_AdelEqProof_cpt__twConj_aa48c22f7bf6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:27:47.172616+00:00
-- url     : https://prove2.me/theorems/8e4eac12-fad4-504c-be60-22f11feceb57
-- title:
--   P2 M Global Theory Companion Theory Adel Eq Proof cpt  tw Conj aa48c22f7bf6: P2 M Global Theory Companion Theory Adel Eq Proof cpt  tw Conj aa48c22f7bf6
-- statement:
--   The P2 M Global Theory Companion Theory Adel Eq Proof cpt  tw Conj aa48c22f7bf6 construction uses the P2 M Global Theory Companion Theory Adel Eq Proof cpt  tw Conj aa48c22f7bf6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapPFinThetaGL.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapPFinThetaGL.lean#L99-L102

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_87.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapPFinThetaGL
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelEqProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n a b : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_AdelEqProof_cpt__twConj_aa48c22f7bf6 (hT : TranslAd) (w : Pl E) (u : GL (Fin n) E) (hu : IsTransl u) (x : GA E n) (d : GL (Fin n) E) :
    cpt' w u (twConj (thetaA E n) x (ratGL E n d)) = GeneralLinearGroup.map (pLoc E w) (thF E n
      ((GeneralLinearGroup.map (pFin E) x)⁻¹ * ratF E n (d * u⁻¹) * thF E n (GeneralLinearGroup.map (pFin E) x))) := by sorry

alias «GlobalTheory».«CompanionTheory».«AdelEqProof».«cpt'_twConj» := P2M_GlobalTheory_CompanionTheory_AdelEqProof_cpt__twConj_aa48c22f7bf6
