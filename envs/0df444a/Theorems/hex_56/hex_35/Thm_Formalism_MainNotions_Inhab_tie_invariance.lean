-- Prove2me | Theorems.hex_56.hex_35.Thm_Formalism_MainNotions_Inhab_tie_invariance
-- name    : Formalism.MainNotions.Inhab.tie_invariance
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:04:40.255302+00:00
-- url     : https://prove2.me/theorems/5635f75f-8ebf-5454-a90d-8b6cd5f4cd7b
-- title:
--   Inhab: tie invariance
-- statement:
--   The Inhab construction uses the tie invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L216-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TiesView.lean#L216-L240

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits

theorem Formalism.MainNotions.Inhab.tie_invariance {D D' : D7} (L0 : SizeData₂ D) (L0' : SizeData₂ D') (X0 : G.Inst D L0) (X0' : G.Inst D' L0')
    (K : G.Consts) (dr dr' : Set ℕ) (len : D.what₂.Word → D.what₂.places.Pl → ℚ)
    (len' : D'.what₂.Word → D'.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n) (hw' : 1 ≤ L0'.sc.w'' D'.R.n)
    (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
    (hg' : ∀ i, ¬ (G.IsResidueClassZero D' (D'.host.g i) ∨ G.IsSg D' (D'.host.g i)))
    (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
    (hu' : ∀ w, D'.what₂.muAt w = D'.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D'.R.m → Fval L0' j w = 0)
    (hA : allOf X0 = allOf X0') :
    (∀ (t : D.host.TT) (t' : D'.host.TT), (t : D.R.A).val = (t' : D'.R.A).val →
      ∀ j p e, (tieWeightData L0 X0 K dr len hw hg hu).wPart j t p e =
        (tieWeightData L0' X0' K dr' len' hw' hg' hu').wPart j t' p e) ∧
    ∀ p : ℕ, p.Prime →
      gainTot (tieWeightData L0 X0 K dr len hw hg hu) p = gainTot (tieWeightData L0' X0' K dr' len' hw' hg' hu') p ∧
      ioTot (tieWeightData L0 X0 K dr len hw hg hu) p = ioTot (tieWeightData L0' X0' K dr' len' hw' hg' hu') p ∧
      ((UnderSupp L0 p ↔ UnderSupp L0' p) →
        TTwVals (tieWeightData L0 X0 K dr len hw hg hu) p = TTwVals (tieWeightData L0' X0' K dr' len' hw' hg' hu') p) := by sorry
