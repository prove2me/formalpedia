-- Prove2me | Theorems.hex_d2.hex_6b.Thm_P2M_Formalism_BasicNotions_Examples__TwB_delta_ker_3bdb029a41af
-- name    : P2M_Formalism_BasicNotions_Examples__TwB_delta_ker_3bdb029a41af
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:54:22.298937+00:00
-- url     : https://prove2.me/theorems/d26bdb53-39ed-4a78-a717-e93aa35e5e0e
-- title:
--   P2 M Formalism Basic Notions Examples  Tw B delta ker 3bdb029a41af: P2 M Formalism Basic Notions Examples  Tw B delta ker 3bdb029a41af
-- statement:
--   The P2 M Formalism Basic Notions Examples  Tw B delta ker 3bdb029a41af construction uses the P2 M Formalism Basic Notions Examples  Tw B delta ker 3bdb029a41af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocH.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocH.lean#L83-L85

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_3e.hex_6e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocG
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc LB
attribute [instance] RcgAt.grpRCG RcgAt.finRCG
open Formalism.BasicNotions.Examples₂.TwB
variable {R : Ranks} (H : Host R) (F : Type) [Field F] [NumberField F]
  {Ω : Type} [Field Ω] [Algebra H.E Ω] {cc : Ω ≃+* Ω}
variable (dg : ∀ l : ℕ, DeltaGap H cc (pOf H l))
variable (l : ℕ) [hl : Fact l.Prime]

theorem P2M_Formalism_BasicNotions_Examples__TwB_delta_ker_3bdb029a41af : (delta H F dg l).ker = (dOf H dg l).ker := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«TwB».«delta_ker» := P2M_Formalism_BasicNotions_Examples__TwB_delta_ker_3bdb029a41af
