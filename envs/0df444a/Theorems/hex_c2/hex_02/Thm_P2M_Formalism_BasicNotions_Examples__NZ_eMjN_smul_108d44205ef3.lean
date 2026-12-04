-- Prove2me | Theorems.hex_c2.hex_02.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eMjN_smul_108d44205ef3
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eMjN_smul_108d44205ef3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T19:59:25.650298+00:00
-- url     : https://prove2.me/theorems/c20234eb-e91e-5082-a405-3a33ab67680e
-- title:
--   P2 M Formalism Basic Notions Examples  NZ e Mj N smul 108d44205ef3: P2 M Formalism Basic Notions Examples  NZ e Mj N smul 108d44205ef3
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ e Mj N smul 108d44205ef3 construction uses the P2 M Formalism Basic Notions Examples  NZ e Mj N smul 108d44205ef3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/EMjNApply.lean#L36-L42

import Definitions.hex_9a.hex_36.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EmbeddingBaseFieldCondition
import Definitions.hex_55.hex_9d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_EMjNApply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.Inhab
open scoped TensorProduct
variable (D : D7) [hL : IsEmpty D.nd.Loc] (C : TwCore D.R D.host D.what₂ D.LL0 D.nd) (I : NzIn C)
  (he : ∀ g : G0g D.nd, D.what₂.embLL ((I.eL g : ↥D.LL0) : D.what₂.LL) = D.ntypes.e0.coeff g)
  (E : EmbC D C)
variable (M : HLat D.what₂.LL) (w : D.what₂.places.Pl) (j : ℕ) (eI : I.ix j → M.ι)

theorem P2M_Formalism_BasicNotions_Examples__NZ_eMjN_smul_108d44205ef3 (a : D.what₂.LL) (r : C.Ok (E.twI w) 1) (x : M.V)
    (h : E.embW w a = algebraMap (C.Ok (E.twI w) 1) (FractionRing (C.Ok (E.twI w) 1)) r) :
    eMjN D C I E M w j eI (a • x) = r • eMjN D C I E M w j eI x := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eMjN_smul» := P2M_Formalism_BasicNotions_Examples__NZ_eMjN_smul_108d44205ef3
