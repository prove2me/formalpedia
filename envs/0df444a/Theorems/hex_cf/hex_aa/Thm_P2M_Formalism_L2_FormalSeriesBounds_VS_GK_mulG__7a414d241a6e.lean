-- Prove2me | Theorems.hex_cf.hex_aa.Thm_P2M_Formalism_L2_FormalSeriesBounds_VS_GK_mulG__7a414d241a6e
-- name    : P2M_Formalism_L2_FormalSeriesBounds_VS_GK_mulG__7a414d241a6e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:57:29.433619+00:00
-- url     : https://prove2.me/theorems/cfaa5390-754c-5372-bf52-bdbd1f18c2bc
-- title:
--   P2 M Formalism L2 Formal Series Bounds VS GK mul G  7a414d241a6e: P2 M Formalism L2 Formal Series Bounds VS GK mul G  7a414d241a6e
-- statement:
--   The P2 M Formalism L2 Formal Series Bounds VS GK mul G  7a414d241a6e construction uses the P2 M Formalism L2 Formal Series Bounds VS GK mul G  7a414d241a6e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsE.lean#L246-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProofRowTieValsE.lean#L246-L247

import Definitions.hex_9a.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsCg
import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
variable {Y p} {γ γ' : Orb → Fin 2 → Fin 2 → Pt C 1 dd} (hs : SelfSep Y p) (hG : ∀ o, GmPack Y (p o) (γ o) (γ' o))
include hs hG

theorem P2M_Formalism_L2_FormalSeriesBounds_VS_GK_mulG__7a414d241a6e (o : Orb) (r s : Fin 2) {κ : WVO (IS I0) → C} (h : GK Y p κ) : GK Y p (lamG' Y p o r s * κ) := by sorry

alias «Formalism».«L2».«FormalSeriesBounds».«VS».«GK».«mulG'» := P2M_Formalism_L2_FormalSeriesBounds_VS_GK_mulG__7a414d241a6e
