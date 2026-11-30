-- Prove2me | Theorems.hex_bd.hex_e4.Thm_Formalism_MainNotions_Inhab_tie_TTw_vals
-- name    : Formalism.MainNotions.Inhab.tie_TTw_vals
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:07:31.640942+00:00
-- url     : https://prove2.me/theorems/bde4d7ad-b064-5e5d-a674-1bcd2abae527
-- title:
--   Inhab: tie TTw vals
-- statement:
--   The Inhab construction uses the tie TTw vals property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L288-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/TieTTwValsOfMem.lean#L288-L295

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

theorem Formalism.MainNotions.Inhab.tie_TTw_vals (w : D.what₂.places.Pl) :
    ((tieWeightData L0 X0 K dr len hw hg hu).TTw w).image (fun t : D.host.TT => (t : D.R.A).val) =
      (G.TTP X0 K (G.aL L0) (G.bL L0) (D.what₂.places.resChar w)).image Formalism.HC.Frame.A.val := by sorry
