-- Prove2me | Theorems.hex_54.hex_09.Thm_P2M_Formalism_BasicNotions_Examples__TwB_F_le_a229334b9b4c
-- name    : P2M_Formalism_BasicNotions_Examples__TwB_F_le_a229334b9b4c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:32.830978+00:00
-- url     : https://prove2.me/theorems/540918c2-cd0f-5fae-b50f-d54f775d362c
-- title:
--   P2 M Formalism Basic Notions Examples  Tw B F le a229334b9b4c: P2 M Formalism Basic Notions Examples  Tw B F le a229334b9b4c
-- statement:
--   The P2 M Formalism Basic Notions Examples  Tw B F le a229334b9b4c construction uses the P2 M Formalism Basic Notions Examples  Tw B F le a229334b9b4c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocH.lean#L71-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocH.lean#L71-L71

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

theorem P2M_Formalism_BasicNotions_Examples__TwB_F_le_a229334b9b4c : KE l F ≤ (LLf H F dg l).1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«TwB».«F_le» := P2M_Formalism_BasicNotions_Examples__TwB_F_le_a229334b9b4c
