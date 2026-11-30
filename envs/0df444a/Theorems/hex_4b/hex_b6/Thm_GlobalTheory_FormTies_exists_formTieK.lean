-- Prove2me | Theorems.hex_4b.hex_b6.Thm_GlobalTheory_FormTies_exists_formTieK
-- name    : GlobalTheory.FormTies.exists_formTieK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:32:27.180202+00:00
-- url     : https://prove2.me/theorems/4bb684ce-4003-5c5a-b75f-56464d6fa299
-- title:
--   Form Ties: exists form Tie K
-- statement:
--   The Form Ties construction uses the exists form Tie K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/EmbShortThLeThetaPlain.lean#L196-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Jets/EmbShortThLeThetaPlain.lean#L196-L226

import Mathlib
import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_57.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClassPins
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_bd.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Jets_EmbShortThLeThetaPlain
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
open GlobalTheory GlobalTheory.FormTies
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
variable {D : D7}

theorem GlobalTheory.FormTies.exists_formTieK {B : WeightFamilies.Prov D} {P6 : ModuliIntegralCharts.Prov D} (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D)
    {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra B.KO K]
    {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {oc : OnConst}
    (O : OnObj S P oc) (jj : Bs.J → ℕ) (X : HeightOneSpectrum (𝓞 K) → ∀ i, WeightAlgebra.PJ D B P6 (jj i))
    (p : HeightOneSpectrum (𝓞 K) → ℕ) (ka wL wF : ∀ i, WeightFamilies.Wt D (jj i)) (T : ℕ)
    (ρ : ∀ i, Representation B.KO P (B.Cusp (jj i) (ka i))) :
    ∃ (O' : OnObj S P oc) (z : ∀ i, (Fin (O'.nZ i) → K) ≃ₗ[K] K ⊗[B.KO] B.Cusp (jj i) (ka i)),
      (∀ i, O'.nZ i = Module.finrank B.KO (B.Cusp (jj i) (ka i))) ∧ O'.pde = O.pde ∧ O'.U = O.U ∧
      ∀ v i, FormTieK (X v i) hinj EX (p v) (ka i) (wL i) (wF i) T O' v i (z i) (fun g F => ρ i g F) := by sorry
