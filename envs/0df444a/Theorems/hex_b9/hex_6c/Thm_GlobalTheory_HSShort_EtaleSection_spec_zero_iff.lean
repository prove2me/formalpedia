-- Prove2me | Theorems.hex_b9.hex_6c.Thm_GlobalTheory_HSShort_EtaleSection_spec_zero_iff
-- name    : GlobalTheory.HSShort.EtaleSection.spec_zero_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T19:03:40.56612+00:00
-- url     : https://prove2.me/theorems/b96c2e9c-550d-5211-9eab-e7879115dd51
-- title:
--   Etale Section: spec zero iff
-- statement:
--   The Etale Section construction uses the spec zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearSectionEtaleOfSquarefreeChowForm.lean#L21-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearSectionEtaleOfSquarefreeChowForm.lean#L21-L45

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_47.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AevalEqZeroOfMemConeIdeal
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_fc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqIsoSpecComp
import Definitions.hex_29.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPtOfMemConeOfIsAlgClosed
import Definitions.hex_ba.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChowFormZeroSetExtensionFieldIffCommonConeZeroStatement
import Definitions.hex_62.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSectionEtaleOfSquarefreeChowForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HSCore GlobalTheory.HSChoice GlobalTheory.HSShort
open GlobalTheory.HSChoice.EtaleSection
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.EtaleSection

theorem GlobalTheory.HSShort.EtaleSection.spec_zero_iff {F : Type} [Field F] [NumberField F] (T : Tuple F) (hT : T.IsGeometric) (δ : ℕ)
    (f : MvPolynomial (Fin (T.D + 1) × Fin T.N) F) (hf : IsChowForm T.imageIdeal T.D δ f)
    (E : Type) [Field E] [Algebra F E] (s : Fin T.D → Fin T.N → E) (ξ : Fin T.N → AlgebraicClosure E) :
    eval (fun p => ξ p.2) (spec (fun i j => algebraMap E (AlgebraicClosure E) (s i j)) f) = 0 ↔
      ∃ x ∈ T.geomPts E (T.linSection E s),
        ∑ j, ξ j * T.coords (LinSys.toBase x : T.Pt (AlgebraicClosure E)).1 j = 0 := by sorry
