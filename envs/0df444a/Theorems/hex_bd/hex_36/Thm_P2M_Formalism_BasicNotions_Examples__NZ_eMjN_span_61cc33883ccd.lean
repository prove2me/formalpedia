-- Prove2me | Theorems.hex_bd.hex_36.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eMjN_span_61cc33883ccd
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eMjN_span_61cc33883ccd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:00:53.357653+00:00
-- url     : https://prove2.me/theorems/bd367fe1-5dfa-584d-bf2a-1a0d526cf325
-- title:
--   P2 M Formalism Basic Notions Examples  NZ e Mj N span 61cc33883ccd: P2 M Formalism Basic Notions Examples  NZ e Mj N span 61cc33883ccd
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ e Mj N span 61cc33883ccd construction uses the P2 M Formalism Basic Notions Examples  NZ e Mj N span 61cc33883ccd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L82-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L82-L107

import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Definitions.hex_55.hex_9d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EMjNApply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (E : EmbC D C)
variable (M : HLat D.what₂.LL) (w : D.what₂.places.Pl) (j : ℕ) (eI : I.ix j → M.ι)
variable (hb : Function.Bijective eI)
include hb

theorem P2M_Formalism_BasicNotions_Examples__NZ_eMjN_span_61cc33883ccd (hM : M.L = Submodule.span (𝓞 D.what₂.LL) (Set.range M.b)) :
    Submodule.span (C.Ok (E.twI w) 1) (eMjN D C I E M w j eI '' (M.L : Set M.V)) =
      Submodule.span (C.Ok (E.twI w) 1) (Set.range (sv D C I E w j)) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eMjN_span» := P2M_Formalism_BasicNotions_Examples__NZ_eMjN_span_61cc33883ccd
