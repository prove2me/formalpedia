-- Prove2me | Theorems.hex_b2.hex_a7.Thm_Formalism_MainNotions_G_symbolGeneratorData_hom_iff
-- name    : Formalism.MainNotions.G.symbolGeneratorData.hom_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:47:15.423023+00:00
-- url     : https://prove2.me/theorems/b2a75db7-e56a-4b79-96e6-23c5cce9f504
-- title:
--   symbol Generator Data: hom iff
-- statement:
--   The symbol Generator Data construction uses the hom iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PathWeight/FixedSymbolFactorIntegral.lean#L18-L22

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
local notation "PP" => MvPolynomial (TV n' k) (KK O)

theorem Formalism.MainNotions.G.symbolGeneratorData.hom_iff {R : Type*} [CommRing R] (P : MvPolynomial (TV n' k) R) (o : ℕ) :
    (∀ m ∈ P.support, normDeg r m = o) ↔ IsWeightedHomogeneous (normalVariableWeight n' k r) P o := by sorry
