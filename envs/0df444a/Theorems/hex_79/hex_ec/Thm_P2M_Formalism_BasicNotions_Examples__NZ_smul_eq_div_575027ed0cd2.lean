-- Prove2me | Theorems.hex_79.hex_ec.Thm_P2M_Formalism_BasicNotions_Examples__NZ_smul_eq_div_575027ed0cd2
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_smul_eq_div_575027ed0cd2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:18:38.872715+00:00
-- url     : https://prove2.me/theorems/79ecf89f-f31f-5a67-aadd-082ad7c1e138
-- title:
--   P2 M Formalism Basic Notions Examples  NZ smul eq div 575027ed0cd2: P2 M Formalism Basic Notions Examples  NZ smul eq div 575027ed0cd2
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ smul eq div 575027ed0cd2 construction uses the P2 M Formalism Basic Notions Examples  NZ smul eq div 575027ed0cd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZColD.lean#L50-L53

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_5b.hex_50.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColB
import Definitions.hex_85.hex_cb.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZColD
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open NumberField IsDedekindDomain Formalism.MainNotions.G Classical
variable {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
variable [Module K V] [IsScalarTower (𝓞 K) K V]

theorem P2M_Formalism_BasicNotions_Examples__NZ_smul_eq_div_575027ed0cd2 (a b : 𝓞 K) (hb : b ≠ 0) (x : V) :
    a • x = (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) • (b • x) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«smul_eq_div» := P2M_Formalism_BasicNotions_Examples__NZ_smul_eq_div_575027ed0cd2
