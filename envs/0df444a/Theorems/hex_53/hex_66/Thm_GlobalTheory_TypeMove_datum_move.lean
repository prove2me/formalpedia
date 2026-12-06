-- Prove2me | Theorems.hex_53.hex_66.Thm_GlobalTheory_TypeMove_datum_move
-- name    : GlobalTheory.TypeMove.datum_move
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:55:24.754185+00:00
-- url     : https://prove2.me/theorems/5366a389-9996-5a48-bdac-41533eaa3e5f
-- title:
--   Type Move: datum move
-- statement:
--   The Type Move construction uses the datum move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypePlacesDatumMoveToFullRank.lean#L140-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TypePlacesDatumMoveToFullRank.lean#L140-L160

import Mathlib
import Definitions.hex_b2.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerDatTuple
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_36.hex_b1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDeltaDelAtOwnAt
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_cb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionSchrodingerModelFiniteIdempotent
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_12.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaSeriesIntegralSourceTranslationRightMul
import Definitions.hex_a4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHomLatticeIffFrameStabilizerActMem
import Definitions.hex_21.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemHatSwap
import Definitions.hex_0c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSymplecticBasisToMatrixOffDiagDvd
import Definitions.hex_c9.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelPlacesNotIsConjPlaceRealDat
import Definitions.hex_43.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesDisjointTwistPlaces
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetOneMulStdBlockStatement
import Definitions.hex_a7.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryLiftDetOneStatement
import Definitions.hex_9a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesDatumMoveToFullRank
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_74.hex_a7.Thm_GlobalTheory_TraceLattice_datum_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Datum Formalism.IndefR.Lev
open GlobalTheory.FormTies GlobalTheory.OnTies GlobalTheory.TraceClassRank
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OnCmp GlobalTheory.BigOn GlobalTheory.RealIndexBound
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.TypeMove
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
open Classical

theorem GlobalTheory.TypeMove.datum_move (R : RealDat D A Ks) (i : Fin D.R.m) (Q : Finset (Pl D.host.E))
    (ξR : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
    (y₀ : ∀ PP : Pl D.host.E, Matrix (Fin (Vc D i).rank) (Fin (Wc D i).rank) (kP PP)) (e : AE D)
    {m : GA D (Vc D i)} (hm : finE (Vc D i) m ∈ St (R.βV i))
    (hQ : ∀ PP ∈ Q, redFn (R.βV i) PP (finE (Vc D i) m) = 1)
    (hM : ∀ PP ∈ R.Pg, ((redFn (R.βV i) PP (finE (Vc D i) m))⁻¹).val * (fun PP : Pl D.host.E => Matrix.of fun (a : Fin (Vc D i).rank) (b : Fin (Wc D i).rank) => if (a : ℕ) = (b : ℕ) then (1 : kP PP) else 0) PP = y₀ PP) (x : WO (Vc D i) (Wc D i)) :
    (fun x : WO (Vc D i) (Wc D i) => if IsHalf (cA D e) x ∧ IsIntM (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) x) then omegaFree R i Q ξR (fun PP : Pl D.host.E => Matrix.of fun (a : Fin (Vc D i).rank) (b : Fin (Wc D i).rank) => if (a : ℕ) = (b : ℕ) then (1 : kP PP) else 0) (fun PP => redM PP (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) x)) else 0) (actO (Vc D i) (Wc D i) m 1 x) = (fun x : WO (Vc D i) (Wc D i) => if IsHalf (cA D e) x ∧ IsIntM (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) x) then omegaFree R i Q ξR y₀ (fun PP => redM PP (frMapAdj (Vc D i) (Wc D i) (R.βV i) (R.βW i) x)) else 0) x := by sorry
