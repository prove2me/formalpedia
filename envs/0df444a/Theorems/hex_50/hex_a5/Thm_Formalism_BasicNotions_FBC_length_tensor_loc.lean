-- Prove2me | Theorems.hex_50.hex_a5.Thm_Formalism_BasicNotions_FBC_length_tensor_loc
-- name    : Formalism.BasicNotions.FBC.length_tensor_loc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:23:45.755825+00:00
-- url     : https://prove2.me/theorems/50a5f649-24c6-5687-acec-76eba8c195f1
-- title:
--   FBC: length tensor loc
-- statement:
--   The FBC construction uses the length tensor loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L193-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/Lemmas.lean#L193-L208

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.FBC
open TensorProduct IsLocalRing

theorem Formalism.BasicNotions.FBC.length_tensor_loc {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime]
    (O : Type*) [CommRing O] [IsLocalRing O] [Algebra A O] [Algebra (Localization.AtPrime P) O]
    [IsScalarTower A (Localization.AtPrime P) O] [IsLocalHom (algebraMap (Localization.AtPrime P) O)]
    [Module.Flat (Localization.AtPrime P) O] (Q : Type*) [AddCommGroup Q] [Module A Q] :
    Module.length O (O ⊗[A] Q) =
      Module.length (Localization.AtPrime P) (LocalizedModule P.primeCompl Q) *
        Module.length O (O ⧸ (maximalIdeal (Localization.AtPrime P)).map (algebraMap (Localization.AtPrime P) O)) := by sorry
