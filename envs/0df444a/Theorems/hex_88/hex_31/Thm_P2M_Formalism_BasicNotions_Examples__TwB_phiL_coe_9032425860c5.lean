-- Prove2me | Theorems.hex_88.hex_31.Thm_P2M_Formalism_BasicNotions_Examples__TwB_phiL_coe_9032425860c5
-- name    : P2M_Formalism_BasicNotions_Examples__TwB_phiL_coe_9032425860c5
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:33.522694+00:00
-- url     : https://prove2.me/theorems/8831daad-ebe0-5191-a6f3-6ccca90ac2f1
-- title:
--   P2 M Formalism Basic Notions Examples  Tw B phi L coe 9032425860c5: P2 M Formalism Basic Notions Examples  Tw B phi L coe 9032425860c5
-- statement:
--   The P2 M Formalism Basic Notions Examples  Tw B phi L coe 9032425860c5 construction uses the P2 M Formalism Basic Notions Examples  Tw B phi L coe 9032425860c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocI.lean#L53-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NDLocI.lean#L53-L53

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_d9.hex_ce.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
import Definitions.hex_09.hex_b7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI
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
open Formalism.BasicNotions.Examples₂.TwB
variable {l : ℕ} [hl : Fact l.Prime] {F : Type} [Field F] (LL : FinExt l) (φ : F →+* PadicAlgCl l)
  (hφ : ∀ x, φ x ∈ LL.1)

theorem P2M_Formalism_BasicNotions_Examples__TwB_phiL_coe_9032425860c5 (x : F) : ((phiL LL φ hφ x : ↥LL.1) : PadicAlgCl l) = φ x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«TwB».«phiL_coe» := P2M_Formalism_BasicNotions_Examples__TwB_phiL_coe_9032425860c5
