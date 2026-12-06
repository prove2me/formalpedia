-- Prove2me | Theorems.hex_a1.hex_b7.Thm_GlobalTheory_TopStep_Model_k2top_invQ
-- name    : GlobalTheory.TopStep.Model.k2top_invQ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:20:21.110424+00:00
-- url     : https://prove2.me/theorems/a1b75933-dbee-5f3c-8a5e-84df5c17397e
-- title:
--   Model: k2top inv Q
-- statement:
--   The Model construction uses the k2top inv Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelGroupNeTopNeBot.lean#L355-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/LevelGroupNeTopNeBot.lean#L355-L410

import Mathlib
import Definitions.hex_6d.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_IntegralGLSuccEmbeddingMemParahoricTimesPrincipa
import Definitions.hex_b8.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelGroupNeTopNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep GlobalTheory.TopStep.Model
variable {X : Fields} {Pr : Primes X} {R : Ranks} {W : Wts X Pr.Word R} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {m2 : ℕ} {u : Pr.Word}

theorem GlobalTheory.TopStep.Model.k2top_invQ (hm : R.m = m2 + 2) (hc : cst.Ok) (hD : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → 2 * cst.M ≤ cst.D P)
    (c : TopDepth R cst.M) {T : ChTh W sel mu u m2} (hT : TameFr T.top)
    (κ : GLQ X.E (R.N R.m) (QE sel (mu : Chr X.F X.E X.K))) (hκ : ∀ P, κ P ∈ prinCong _ P.1 c.1)
    (p : ChPt (R := R) sel mu u (m2 + 1)) (Y : Set (Sp X.E (R.N (m2 + 1)))) (p' : TopPt R sel mu u) :
    topDegreeKTwo W Ch sel mu cst T p Y (((1, 1, κ) : UF X.E (R.N R.m) × GLG X.E (R.N R.m) Pr.vGs × GLQ X.E (R.N R.m) _) • p') =
      topDegreeKTwo W Ch sel mu cst T p Y p' := by sorry
