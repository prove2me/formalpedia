-- Prove2me | Theorems.hex_a3.hex_73.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eMjN_b_3679136c4e7a
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eMjN_b_3679136c4e7a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:58:22.694855+00:00
-- url     : https://prove2.me/theorems/a373b692-723b-5799-8eaa-59035e1f6e45
-- title:
--   P2 M Formalism Basic Notions Examples  NZ e Mj N b 3679136c4e7a: P2 M Formalism Basic Notions Examples  NZ e Mj N b 3679136c4e7a
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ e Mj N b 3679136c4e7a construction uses the P2 M Formalism Basic Notions Examples  NZ e Mj N b 3679136c4e7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L65-L66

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_eMjN_b_3679136c4e7a (a : I.ix j) : eMjN D C I E M w j eI (M.b (eI a)) = sv D C I E w j a := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eMjN_b» := P2M_Formalism_BasicNotions_Examples__NZ_eMjN_b_3679136c4e7a
