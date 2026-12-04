-- Prove2me | Theorems.hex_b9.hex_f5.Thm_GlobalTheory_FinAdIdent_exists_isom
-- name    : GlobalTheory.FinAdIdent.exists_isom
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:45:57.426849+00:00
-- url     : https://prove2.me/theorems/b9f52594-4e5d-554b-8323-8cba5c3e0110
-- title:
--   Fin Ad Ident: exists isom
-- statement:
--   The Fin Ad Ident construction uses the exists isom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryPart.lean#L79-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryPart.lean#L79-L203

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {A : Type} [CommRing A] {n : ℕ}

theorem GlobalTheory.FinAdIdent.exists_isom (S : Subring A) (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) (hS : ∀ x ∈ S, σ x ∈ S) {n' : ℕ} (h : n = n')
    (J : Matrix (Fin n) (Fin n) A) (J' : Matrix (Fin n') (Fin n') A) (β : GL (Fin n) A) (β' : GL (Fin n') A)
    (u : GL (Fin n) S) (u' : GL (Fin n') S)
    (hu : Formalism.UG.cT σ (β * Formalism.UG.bc S.subtype u).val * J * (β * Formalism.UG.bc S.subtype u).val = 1)
    (hu' : Formalism.UG.cT σ (β' * Formalism.UG.bc S.subtype u').val * J' * (β' * Formalism.UG.bc S.subtype u').val = 1)
    (H : Set (Fin n → A)) (H' : Set (Fin n' → A)) (hH : ∀ x, x ∈ H ↔ ∀ i, (β⁻¹).val.mulVec x i ∈ S)
    (hH' : ∀ x, x ∈ H' ↔ ∀ i, (β'⁻¹).val.mulVec x i ∈ S) (p : S) (hp : p * p = p) (hq : (p : A) * σ p = 0) :
    ∃ (j : Matrix (Fin n') (Fin n) A) (U : Matrix (Fin n') (Fin n) S), Function.Bijective j.mulVec ∧
      Formalism.UG.cT σ j * J' * j = J ∧ j.mulVec '' H = H' ∧ β'.val * U.map S.subtype = j * β.val ∧
      ∀ a b, p * U a b = p * if a.val = b.val then 1 else 0 := by sorry
