-- Prove2me | Theorems.hex_d5.hex_4f.Thm_GlobalTheory_T_starProjection_splitCasimir_raising_last
-- name    : GlobalTheory.T.starProjection_splitCasimir_raising_last
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T07:54:58.858402+00:00
-- url     : https://prove2.me/theorems/d54ff517-478f-4f36-b972-19c3c4f5d310
-- title:
--   T: star Projection split Casimir raising last
-- statement:
--   The T construction uses the star Projection split Casimir raising last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/StarProjectionSplitCasimirRaisingLastStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/StarProjectionSplitCasimirRaisingLastStatement.lean#L8-L9

import Mathlib
import Definitions.hex_75.hex_07.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarProjectionSplitCasimirRaisingLast
import Definitions.hex_b8.hex_6f.Def_Formalism_HermitianCurvature_CapelliDeterminantAndBranching
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_7b.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Jets_Imports
import Definitions.hex_7d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarProjectionSplitCasimirRaisingLastStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.starProjection_splitCasimir_raising_last : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (n : ℕ) (E : Fin (n + 1) → Fin (n + 1) → Module.End ℂ V) (Et : Fin (n + 1) → Fin (n + 1) → Module.End ℂ (PiLp 2 (fun _ : Fin (n + 1) => V))) (Om : Module.End ℂ (PiLp 2 (fun _ : Fin (n + 1) => V))) (β : ℂ) (L : Fin (n + 1) → ℤ) (l : Fin (n + 1)), Hyp E β L → (∀ a b x y, inner ℂ (E a b x) y = inner ℂ x (E b a y)) → (∀ a b y c, Et a b y c = E a b (y c) + if c = a then y b else 0) → (∀ y b, Om y b = ∑ c, E c b (y c)) → ∀ (M : Fin n → ℤ) (v : V), v ∈ CapSp (subA E) (shf β M) → (Module.End.eigenspace Om (β + L l + 0)).starProjection (PiLp.single 2 (Fin.last n) v) (Fin.last n) = (GlobalTheory.WigSh.wP L M l : ℂ) • v := by sorry
