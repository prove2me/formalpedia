-- Prove2me | Theorems.hex_7a.hex_92.Thm_P2M_Formalism_BasicNotions_Examples__NZ_evS_eSum__e7dfe91ae01d
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_evS_eSum__e7dfe91ae01d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:49.205082+00:00
-- url     : https://prove2.me/theorems/7a92047b-e1c0-5bd7-86df-6a160431fbc6
-- title:
--   P2 M Formalism Basic Notions Examples  NZ ev S e Sum  e7dfe91ae01d: P2 M Formalism Basic Notions Examples  NZ ev S e Sum  e7dfe91ae01d
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ ev S e Sum  e7dfe91ae01d construction uses the P2 M Formalism Basic Notions Examples  NZ ev S e Sum  e7dfe91ae01d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L55-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZTypeL.lean#L55-L70

import Definitions.hex_06.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeH
import Definitions.hex_9a.hex_91.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeL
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
open Formalism.BasicNotions NumberField IsDedekindDomain Polynomial
attribute [local instance] neZero_g fact_g Classical.propDecidable
variable {R : Ranks} (H : Host R)
variable (K : Type) [Field K] [CharZero K]
variable (Lb : Lbl H) (what₂ : Rows.Data R) (h : NHyp H what₂)

theorem P2M_Formalism_BasicNotions_Examples__NZ_evS_eSum__e7dfe91ae01d {K : Type} [Field K] {I : Type} [Fintype I] [dI : DecidableEq I] {G : I → Type} [∀ i, Group (G i)]
    [∀ i, Finite (G i)] {L : I → Type} [∀ i, Fintype (L i)] (E : ∀ i, L i → MonoidAlgebra K (G i))
    (S : (∀ i, L i) → Prop) (ψ : ∀ i, G i → K) (b : ∀ i, L i) (hb : S b)
    (h1 : ∀ i, evS (ψ i) (E i (b i)) = 1) (h0 : ∀ i l, l ≠ b i → evS (ψ i) (E i l) = 0) :
    evS (fun g : ∀ i, G i => ∏ i, ψ i (g i)) (@eSum K _ I _ G _ _ L _ dI E S) = 1 := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«evS_eSum'» := P2M_Formalism_BasicNotions_Examples__NZ_evS_eSum__e7dfe91ae01d
