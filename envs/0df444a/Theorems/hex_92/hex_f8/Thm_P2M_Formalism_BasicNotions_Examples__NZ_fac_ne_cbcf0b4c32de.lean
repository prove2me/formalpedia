-- Prove2me | Theorems.hex_92.hex_f8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_fac_ne_cbcf0b4c32de
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_fac_ne_cbcf0b4c32de
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:55:45.921641+00:00
-- url     : https://prove2.me/theorems/92f86052-abfd-5845-ba9a-cc667ca59c53
-- title:
--   P2 M Formalism Basic Notions Examples  NZ fac ne cbcf0b4c32de: P2 M Formalism Basic Notions Examples  NZ fac ne cbcf0b4c32de
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ fac ne cbcf0b4c32de construction uses the P2 M Formalism Basic Notions Examples  NZ fac ne cbcf0b4c32de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZRowV.lean#L85-L86

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_56.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowV
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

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
open Formalism.BasicNotions MvPolynomial
variable {Lt : Type} (N0 N1 : ℕ) (l : ℕ) [Fact l.Prime]

theorem P2M_Formalism_BasicNotions_Examples__NZ_fac_ne_cbcf0b4c32de (μ : (Lt × Fin N0 × Fin N1) →₀ ℕ) : (μ.prod fun _ n => (n.factorial : ℂ_[l])) ≠ 0 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«fac_ne» := P2M_Formalism_BasicNotions_Examples__NZ_fac_ne_cbcf0b4c32de
