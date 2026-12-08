-- Prove2me | Theorems.hex_76.hex_8d.Thm_Formalism_MainNotions_TestSideWords_nsAt_of
-- name    : Formalism.MainNotions.TestSideWords.nsAt_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T07:00:44.821749+00:00
-- url     : https://prove2.me/theorems/768d175d-f3ab-5d41-9e90-6b27e1fa427b
-- title:
--   Test Side Words: ns At of
-- statement:
--   The Test Side Words construction uses the ns At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Proposition5Gram.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/Proposition5Gram.lean#L28-L37

import Definitions.hex_aa.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_PlaneCoeff
import Definitions.hex_a8.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_Proposition5Gram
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting

theorem Formalism.MainNotions.TestSideWords.nsAt_of (CH CE C6 C18 : ℝ) (p : ℕ) {n' : ℕ} [NeZero n'] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (w : O) {m : ℕ} (r : ℕ) (TT : Finset (Fin n')) (d deg : Fin n' → ℕ) (K : ℕ) [NeZero r]
    [NeZero K] (hk : m + 1 = r + K) (hrk : r ≤ m + 1) (Fr : Frames n' r) (N₁ G' : ℕ) (Y : ℝ) (c0 cP κ : ℕ) (bD : ℝ)
    {nb : ℕ} (B : Fin nb → RRing O n' (r + K)) (DX : ℕ) (hDX : (DX : ℝ) ≤ bD)
    (h : ∀ G : MvPolynomial (TV n' (m + 1)) (KK O),
      G ∈ OpCl TT c0 (Submodule.span (KK O) (Set.range fun b => symP p O hk hrk Fr cP (p ^ G') (B b))) →
      HasMultideg G d → InWj w G 0 → ¬ InWj w G 1 →
      NSConcl CH CE C6 C18 p r d deg K hk Fr N₁ G' Y cP κ DX G) :
    NSAt CH CE C6 C18 p w r TT d deg K hk hrk Fr N₁ G' Y c0 cP κ bD B := by sorry
