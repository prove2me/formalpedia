-- Prove2me | Theorems.hex_d1.hex_9d.Thm_GlobalTheory_HeckeGal_IsLAdicOf_eq_of_isGlobalArtin
-- name    : GlobalTheory.HeckeGal.IsLAdicOf.eq_of_isGlobalArtin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:22:37.550484+00:00
-- url     : https://prove2.me/theorems/d19df596-aa74-52b7-870f-474a1a556249
-- title:
--   Is LAdic Of: eq of is Global Artin
-- statement:
--   The Is LAdic Of construction uses the eq of is Global Artin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/HeckeLAdicCharacterAboveIff.lean#L35-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/HeckeLAdicCharacterAboveIff.lean#L35-L50

import Mathlib
import Definitions.hex_4f.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharAbove
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_93.hex_16.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterAboveIff_a748025deecfa075
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
open GlobalTheory GlobalTheory.HeckeGal

theorem GlobalTheory.HeckeGal.IsLAdicOf.eq_of_isGlobalArtin {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
    [IsAlgClosure E Ω] {l : ℕ} [Fact l.Prime] {art art' : Ideles E →* Gab E Ω} (ha : IsGlobalArtin art)
    (ha' : IsGlobalArtin art') {ι : Qbar l ≃+* ℂ} {χ : HChar E} {n : (E →+* ℂ) → ℤ} {μ μ' : G E Ω →* (Qbar l)ˣ}
    (hμ : Continuous μ) (hμ' : Continuous μ') (h : IsLAdicOf art ι χ n μ) (h' : IsLAdicOf art' ι χ n μ') :
    μ = μ' := by sorry
