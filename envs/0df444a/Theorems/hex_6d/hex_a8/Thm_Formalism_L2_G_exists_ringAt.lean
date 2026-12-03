-- Prove2me | Theorems.hex_6d.hex_a8.Thm_Formalism_L2_G_exists_ringAt
-- name    : Formalism.L2.G.exists_ringAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T05:33:12.286149+00:00
-- url     : https://prove2.me/theorems/6da8aa23-47a5-5965-9d18-e06c8b1dba71
-- title:
--   G: exists ring At
-- statement:
--   The G construction uses the exists ring At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ExtWEx.lean#L136-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PerfectRings/ExtWEx.lean#L136-L142

import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_b2.hex_7b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ExtWEx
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
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G IsLocalRing IntermediateField NumberField IsDedekindDomain
variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {LL : Type} [Field LL] [NumberField LL]

theorem Formalism.L2.G.exists_ringAt (w : HeightOneSpectrum (𝓞 LL)) (hw : (p : 𝓞 LL) ∈ w.asIdeal) :
    ∃ τ : LL →+* Om p n, ∀ x : LL,
      w.valuation LL x ≤ 1 ↔ embL τ x ∈ Set.range (algebraMap (Ot τ) (Lt τ)) := by sorry
