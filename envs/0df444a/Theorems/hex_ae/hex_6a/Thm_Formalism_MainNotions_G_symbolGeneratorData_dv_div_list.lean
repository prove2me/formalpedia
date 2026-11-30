-- Prove2me | Theorems.hex_ae.hex_6a.Thm_Formalism_MainNotions_G_symbolGeneratorData_dv_div_list
-- name    : Formalism.MainNotions.G.symbolGeneratorData.dv_div_list
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:57:12.499789+00:00
-- url     : https://prove2.me/theorems/ae6a841a-68a7-5496-9675-6bec9f1feca5
-- title:
--   symbol Generator Data: dv div list
-- statement:
--   The symbol Generator Data construction uses the dv div list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L172-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/DvDegOtherMono.lean#L172-L205

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_16.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_DvDegOtherMono
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {R0 : Type} [CommRing R0] [IsDomain R0] {ι : Type} [Fintype ι] {r : ℕ} [NeZero r]

theorem Formalism.MainNotions.G.symbolGeneratorData.dv_div_list (hE : FieldMultidegreeDivisibility) (LL : Letters ι) (tasks : List (Set ι × (Fin r → ι) × ℕ)) :
    (∀ t ∈ tasks, Function.Injective t.2.1 ∧ ∀ l, t.2.1 l ∈ t.1 ∧ LL.vec (t.2.1 l) = true) →
    ∀ (d : ι → ℕ) (G : MvPolynomial (ι × Fin r) R0), G ∈ Pol R0 r d →
    (∀ t ∈ tasks, (((otherVectorDegree LL t.1 t.2.1 d : ℤ) + (((tasks.map fun t => t.2.2).sum : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤
      valS LL t.1 G) →
    ∃ (d' : ι → ℕ) (Qt : MvPolynomial (ι × Fin r) R0), Qt ∈ Pol R0 r d' ∧
      G = (tasks.map fun t => letterDeterminant R0 t.2.1 ^ t.2.2).prod * Qt ∧
      ∀ (S' : Set ι) (x : ℤ), ((x : ℤ) : WithTop ℤ) ≤ valS LL S' G →
        ((x - (((tasks.map fun t => t.2.2).sum : ℕ) : ℤ) : ℤ) : WithTop ℤ) ≤ valS LL S' Qt := by sorry
