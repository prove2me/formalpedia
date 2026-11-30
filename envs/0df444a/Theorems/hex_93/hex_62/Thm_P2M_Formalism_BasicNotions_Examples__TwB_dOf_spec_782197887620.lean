-- Prove2me | Theorems.hex_93.hex_62.Thm_P2M_Formalism_BasicNotions_Examples__TwB_dOf_spec_782197887620
-- name    : P2M_Formalism_BasicNotions_Examples__TwB_dOf_spec_782197887620
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:55:38.300847+00:00
-- url     : https://prove2.me/theorems/9362acde-44c1-56d3-8b1b-2b55ebc001f0
-- title:
--   P2 M Formalism Basic Notions Examples  Tw B d Of spec 782197887620: P2 M Formalism Basic Notions Examples  Tw B d Of spec 782197887620
-- statement:
--   The P2 M Formalism Basic Notions Examples  Tw B d Of spec 782197887620 construction uses the P2 M Formalism Basic Notions Examples  Tw B d Of spec 782197887620 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocH.lean#L52-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocH.lean#L52-L55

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

theorem P2M_Formalism_BasicNotions_Examples__TwB_dOf_spec_782197887620 (l : ℕ) : IsOpen ((dOf H dg l).ker : Set (Formalism.ConjugateSelfDual.G H.E Ω)) ∧ AntiHom cc (dOf H dg l) ∧
    RamExactly (dOf H dg l) (placesOver H.E (pOf H l)) ∧
    ∀ v ∈ placesOver H.E (pOf H l), ∀ A : ValuationSubring Ω, IsPlaceOver A v →
      Nat.card ((Ine (F := H.E) A).map (dOf H dg l)) = 15 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«TwB».«dOf_spec» := P2M_Formalism_BasicNotions_Examples__TwB_dOf_spec_782197887620
