-- Prove2me | Theorems.hex_4c.hex_d1.Thm_GlobalTheory_Mem_Col2_RowTie_exists_cls
-- name    : GlobalTheory.Mem.Col2.RowTie.exists_cls
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T06:01:45.893708+00:00
-- url     : https://prove2.me/theorems/4cd14a63-6d0b-5297-baa2-5cc483ea03af
-- title:
--   Row Tie: exists cls
-- statement:
--   The Row Tie construction uses the exists cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UfGLRatHom.lean#L155-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UfGLRatHom.lean#L155-L282

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryOfIsON
import Definitions.hex_64.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBasisAtOfIsLocBasis
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PlacesOverConjPrimes
import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
import Definitions.hex_95.hex_61.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfFrobeniusSimilitude
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UfGLRatHom
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.RowTie
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Formalism.UG
open scoped TensorProduct
variable {X : Fields} (hc : CMData X.F X.E) {n : ℕ} [NeZero n] {SG Q : Finset (HeightOneSpectrum (𝓞 X.E))}
  (Λ : LevFam X.E X.K n SG) (Θ : LevQFam X.E X.K n Q) (pref : DecoF X.E n ∅ SG Q → Prop) (σ : X.K →+* ℂ)
local notation "ιA" => inclE (F := X.F) (FiniteAdeleRing (𝓞 X.F) X.F)
set_option maxHeartbeats 4000000

theorem GlobalTheory.Mem.Col2.RowTie.exists_cls (hQ : Q = ∅) (hs : ∀ P ∈ uSG SG ∅, conjPrime₂ P ∉ uSG SG ∅) (f : ℕ) (J : Matrix (Fin n) (Fin n) X.E) (hJ : J = 1)
    (bad : Set (HeightOneSpectrum (𝓞 X.F))) (hb : bad = plUnder X.F SG) :
    ∃ (L : StepLevel X.F X.E hc.sig J 1 f bad)
      (R : RecCls hc J L.Lb L.U (stp Λ Θ pref).Stab fun c => ((stp Λ Θ pref).rep c).1.1.deco.1.N),
      (∀ x, x ∈ L.Lb ↔ x ∈ stdLat X.E n) ∧ (∀ c, IsPtOf hc (R.y c).1 ((stp Λ Θ pref).rep c).1.1) ∧
      (∀ c (x : GL (Fin n) (AfE X.F X.E)) (q : DecoF X.E n ∅ SG Q), IsPtOf hc ((R.y c).1 * x) q →
        (x ∈ L.U ↔ ∃ κ : (stp Λ Θ pref).G c.1, (stp Λ Θ pref).gam c.1 κ = 1 ∧
          ((stp Λ Θ pref).act c.1 κ ((stp Λ Θ pref).rep c)).1.1 = q)) ∧
      (∀ c (x : L.U) (κ : (stp Λ Θ pref).G c.1), (stp Λ Θ pref).gam c.1 κ = 1 →
        IsPtOf hc ((R.y c).1 * x.1) ((stp Λ Θ pref).act c.1 κ ((stp Λ Θ pref).rep c)).1.1 →
        ((L.chi x : ℂˣ) : ℂ) = σ (((stp Λ Θ pref).chr c.1 κ : X.Kˣ) : X.K)) ∧
      (∀ c s, (R.stabI c s).1 = (stp Λ Θ pref).gam c.1 s.1) ∧
      ∀ c (s : (stp Λ Θ pref).Stab c) (κ : L.U), (R.y c).1 = bc ιA (R.stabI c s).1 * (R.y c).1 * κ.1 →
        ((L.chi κ : ℂˣ) : ℂ) = σ (((stp Λ Θ pref).chr c.1 s.1 : X.Kˣ) : X.K) := by sorry
