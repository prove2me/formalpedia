-- Prove2me | Theorems.hex_8e.hex_4f.Thm_Formalism_MainNotions_Inhab_tie_gainTot_below
-- name    : Formalism.MainNotions.Inhab.tie_gainTot_below
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:07:46.432127+00:00
-- url     : https://prove2.me/theorems/8e4f8d82-7063-5758-8d2a-d1a4f027f833
-- title:
--   Inhab: tie gain Tot below
-- statement:
--   The Inhab construction uses the tie gain Tot below property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L224-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L224-L243

import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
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
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
attribute [instance] FieldData.fld FieldData.nf
variable {D : D7} (L0 : SizeData₂ D) (X0 : G.Inst D L0) (K : G.Consts) (dr : Set ℕ)
  (len : D.what₂.Word → D.what₂.places.Pl → ℚ) (hw : 1 ≤ L0.sc.w'' D.R.n)
  (hg : ∀ i, ¬ (G.IsResidueClassZero D (D.host.g i) ∨ G.IsSg D (D.host.g i)))
  (hu : ∀ w, D.what₂.muAt w = D.what₂.mu0 → ∀ j, 1 ≤ j → j ≤ D.R.m → Fval L0 j w = 0)
open Classical

theorem Formalism.MainNotions.Inhab.tie_gainTot_below (p : ℕ) (hp : p.Prime) (hle : (p : ℝ) ≤ L0.sc.X'' D.R.n) :
    gainTot (tieWeightData L0 X0 K dr len hw hg hu) p = 2 * Real.log p *
      ((if G.IsResidueClassZero D p ∨ G.IsSg D p then ∑ j ∈ SizeData₂.lifts D, G.gainP X0 K (G.aL L0) (G.bL L0) p j else 0) -
        G.tauP X0 K (G.aL L0) (G.bL L0) p) := by sorry
