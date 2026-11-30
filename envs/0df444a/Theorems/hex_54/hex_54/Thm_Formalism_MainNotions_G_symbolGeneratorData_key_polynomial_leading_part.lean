-- Prove2me | Theorems.hex_54.hex_54.Thm_Formalism_MainNotions_G_symbolGeneratorData_key_polynomial_leading_part
-- name    : Formalism.MainNotions.G.symbolGeneratorData.key_polynomial_leading_part
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:02.893536+00:00
-- url     : https://prove2.me/theorems/5454c995-35d7-5b8f-9eb5-71d51ae96771
-- title:
--   symbol Generator Data: key polynomial leading part
-- statement:
--   The symbol Generator Data construction uses the key polynomial leading part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L339-L364
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/LetterWeightPos.lean#L339-L364

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_b0.hex_fa.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LetterWeightPos
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (Cx : Ctx p n' r K O) (j : ℤ)

theorem Formalism.MainNotions.G.symbolGeneratorData.key_polynomial_leading_part (D : Formalism.BasicNotions.D7) (hB2 : admB2 D) (hC1 : CoefficientValuationLemma D) (B : Fin (Mj Cx.Fr j) → ℕ)
    (Pth : PPath (r + K) (Mj Cx.Fr j) (LLs Cx.Fr j).toLetters B) (I : ℤ → Finset (Fin (r + K))) (s : Finset ℤ) :
    bc_KP Cx.S.w Cx.Fr Cx.Q Cx.g
      (C (algebraMap O (KK O) (Cx.S.w ^ ∑ c ∈ s, oc (omL Cx.Fr j p) Pth.mu c)) *
        MvPolynomial.map (algebraMap O (KK O))
          (phSeg O K p Cx.Fr j (plnm Cx.Fr j O K (∏ c ∈ s, plTanCol O Pth.mu c (I c)))))
      (∑ c ∈ s, oc (omL Cx.Fr j p) Pth.mu c) := by sorry
