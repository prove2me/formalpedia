-- Prove2me | Theorems.hex_72.hex_92.Thm_GlobalTheory_FinAdIdent_red_eq
-- name    : GlobalTheory.FinAdIdent.red_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:46:03.220882+00:00
-- url     : https://prove2.me/theorems/72926f50-5d48-5d05-ae45-e0b36827f370
-- title:
--   Fin Ad Ident: red eq
-- statement:
--   The Fin Ad Ident construction uses the red eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIdempotentMulNatPowOfMul.lean#L93-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsIdempotentMulNatPowOfMul.lean#L93-L143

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.FinAdIdent.red_eq (Λ Λ' : Submodule (𝓞 E) (Fin n → E)) (β β' x x' : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (hβ : IsFrame β Λ) (hβ' : IsFrame β' Λ') (j j' : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (h1 : j * j' = 1) (h2 : j' * j = 1)
    (hl : ∀ y ∈ Formalism.L2.Herm.hatL (F := F) Λ', j'.mulVec y ∈ Formalism.L2.Herm.hatL (F := F) Λ)
    (u : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf F E))
    (hu : β'.val * u.map (Formalism.L2.Herm.intAf F E).subtype = j * β.val) (hc : x'.val * j = j * x.val) :
    (x ∈ St β ↔ x' ∈ St β') ∧ (x ∈ St β → ∀ P : Pl E, (∀ a b, resS F P (u a b) = if a.val = b.val then 1 else 0) →
      redFn β' P x' = redFn β P x) := by sorry
