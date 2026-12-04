-- Prove2me | Theorems.hex_d7.hex_38.Thm_GlobalTheory_FinAdIdent_lev_eq
-- name    : GlobalTheory.FinAdIdent.lev_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:49:37.383713+00:00
-- url     : https://prove2.me/theorems/d738469d-eb93-533c-9de8-1fd60c388fb5
-- title:
--   Fin Ad Ident: lev eq
-- statement:
--   The Fin Ad Ident construction uses the lev eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIdempotentMulNatPowOfMul.lean#L149-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIdempotentMulNatPowOfMul.lean#L149-L184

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
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIdempotentMulNatPowOfMul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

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
variable {D : D7}

theorem GlobalTheory.FinAdIdent.lev_eq {n n' : ℕ} (h : n = n') (G : Matrix (Fin n) (Fin n) D.host.E) (G' : Matrix (Fin n') (Fin n') D.host.E)
    (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)) (Λ' : Submodule (𝓞 D.host.E) (Fin n' → D.host.E))
    (β x : GL (Fin n) (EAf D)) (β' x' : GL (Fin n') (EAf D)) (hβ : IsFrame β Λ) (hβ' : IsFrame β' Λ')
    (j : Matrix (Fin n') (Fin n) (EAf D)) (j' : Matrix (Fin n) (Fin n') (EAf D)) (h1 : mmul j j' = 1) (h2 : mmul j' j = 1)
    (hl : ∀ y ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ', j'.mulVec y ∈ Formalism.L2.Herm.hatL (F := D.host.F) Λ)
    (u : Matrix (Fin n') (Fin n) (Formalism.L2.Herm.intAf D.host.F D.host.E))
    (hu : mmul β'.val (u.map (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype) = mmul j β.val) (T : Set (Pl D.host.E))
    (hT : ∀ P ∈ T, ∀ a b, resS D.host.F P (u a b) = if a.val = b.val then 1 else 0)
    (hc : mmul x'.val j = mmul j x.val) (hx : x ∈ UA D.sp.cm G) (hx' : x' ∈ UA D.sp.cm G')
    (L : LevDat D.host.E ℂ n) (hL : ReadIn L T) :
    (x ∈ parLev D.sp.cm G β L ↔ x' ∈ parLev D.sp.cm G' β' (castDat h L)) ∧
      (x ∈ parLev D.sp.cm G β L → (rTup β' (castDat h L) x' : G0 L.Pg L.r) = rTup β L x ∧
        levFn β' (castDat h L) x' = levFn β L x) := by sorry
